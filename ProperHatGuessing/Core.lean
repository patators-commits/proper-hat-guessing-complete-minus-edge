module

public import ProperHatGuessing.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace ProperHatGuessing

open Finset

theorem adj_iff {n : ℕ} (a b : Fin n) :
    (completeGraphMinusEdge n).Adj a b ↔
      a ≠ b ∧ a.val + b.val ≠ 1 := by
  change (a ≠ b ∧
    (a.val + b.val ≠ 1 ∨ b.val + a.val ≠ 1)) ↔ _
  rw [Nat.add_comm b.val a.val]
  simp

theorem clique_adj {n : ℕ} {a b : Fin n}
    (ha : 2 ≤ a.val) (hab : a ≠ b) :
    (completeGraphMinusEdge n).Adj a b := by
  exact (adj_iff a b).2 ⟨hab, by omega⟩

theorem twin_adj {n : ℕ} {a b : Fin n}
    (ha : a.val < 2) :
    (completeGraphMinusEdge n).Adj a b ↔ 2 ≤ b.val := by
  rw [adj_iff]
  constructor
  · rintro ⟨hne, hs⟩
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    omega
  · intro hb
    constructor
    · intro h
      have e := congrArg Fin.val h
      omega
    · omega

namespace Word

variable {α : Type}

theorem splice {a b c d : List α}
    (h : a ++ b = c ++ d) :
    (∃ m, c = a ++ m ∧ b = m ++ d) ∨
    (∃ m, a = c ++ m ∧ d = m ++ b) := by
  induction a generalizing c with
  | nil =>
      exact Or.inl ⟨c, rfl, h⟩
  | cons x a ih =>
      cases c with
      | nil =>
          exact Or.inr ⟨x :: a, rfl, h.symm⟩
      | cons y c =>
          obtain ⟨e, h'⟩ := List.cons.inj h
          subst y
          rcases ih (c := c) h' with
            ⟨m, hm, hr⟩ | ⟨m, hm, hr⟩
          · exact Or.inl ⟨m, congrArg (List.cons x) hm, hr⟩
          · exact Or.inr ⟨m, congrArg (List.cons x) hm, hr⟩

def Rot (w t : List α) : Prop :=
  ∃ a b, w = a ++ b ∧ t = b ++ a

theorem Rot.refl (w : List α) : Rot w w :=
  ⟨[], w, rfl, (List.append_nil w).symm⟩

theorem Rot.symm {w t : List α} (h : Rot w t) : Rot t w := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨b, a, rfl, rfl⟩

theorem Rot.trans {w t u : List α}
    (h : Rot w t) (g : Rot t u) : Rot w u := by
  obtain ⟨a, b, rfl, ht⟩ := h
  obtain ⟨c, d, he, rfl⟩ := g
  rcases splice (ht.symm.trans he) with
    ⟨m, ec, ea⟩ | ⟨m, eb, ed⟩
  · subst c
    subst a
    exact ⟨m, d ++ b, List.append_assoc m d b,
      (List.append_assoc d b m).symm⟩
  · subst b
    subst d
    exact ⟨a ++ c, m, (List.append_assoc a c m).symm,
      List.append_assoc m a c⟩

theorem turn {w : List α} (a b : List α)
    (h : Rot w (a ++ b)) :
    Rot w (b ++ a) :=
  h.trans ⟨a, b, rfl, rfl⟩

theorem Rot.mem {w t : List α} (h : Rot w t)
    (x : α) : x ∈ w ↔ x ∈ t := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  rw [List.mem_append, List.mem_append, or_comm]

theorem Rot.len {w t : List α} (h : Rot w t) :
    w.length = t.length := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  rw [List.length_append, List.length_append, Nat.add_comm]

theorem split_mem {x : α} {w : List α} (h : x ∈ w) :
    ∃ a b, w = a ++ x :: b := by
  induction w with
  | nil => simp at h
  | cons y w ih =>
      rcases List.mem_cons.mp h with e | hm
      · subst y
        exact ⟨[], w, rfl⟩
      · obtain ⟨a, b, e⟩ := ih hm
        exact ⟨y :: a, b, congrArg (List.cons y) e⟩

theorem root {x : α} {w : List α} (h : x ∈ w) :
    ∃ a, Rot w (x :: a) := by
  obtain ⟨a, b, rfl⟩ := split_mem h
  exact ⟨b ++ a, a, x :: b, rfl, rfl⟩

theorem last_split (a : List α) :
    a = [] ∨ ∃ b v, a = b ++ [v] := by
  induction a with
  | nil => exact Or.inl rfl
  | cons x a ih =>
      rcases ih with e | ⟨b, v, e⟩
      · subst a
        exact Or.inr ⟨[], x, rfl⟩
      · subst a
        exact Or.inr ⟨x :: b, v, rfl⟩

variable [DecidableEq α]

def bit (s : Finset α) (x : α) : ℤ :=
  if x ∈ s then 1 else -1

theorem bit_pos {s : Finset α} {x : α} (h : x ∈ s) :
    bit s x = 1 := by
  simp [bit, h]

theorem bit_neg {s : Finset α} {x : α} (h : x ∉ s) :
    bit s x = -1 := by
  simp [bit, h]

def wt (s : Finset α) : List α → ℤ
  | [] => 0
  | x :: t => bit s x + wt s t

def hi (s : Finset α) : List α → ℤ
  | [] => 0
  | x :: t => max (wt s (x :: t)) (hi s t)

def width (s : Finset α) (t : List α) : ℤ :=
  2 * hi s t - wt s t

@[simp] theorem wt_append (s : Finset α) (a b : List α) :
    wt s (a ++ b) = wt s a + wt s b := by
  induction a with
  | nil => simp [wt]
  | cons x a ih =>
      simp only [List.cons_append, wt, ih, add_assoc]

theorem bounds (s : Finset α) (a : List α) :
    0 ≤ hi s a ∧ wt s a ≤ hi s a := by
  induction a with
  | nil => simp [hi, wt]
  | cons x a ih =>
      rw [hi]
      exact ⟨le_trans ih.1 (le_max_right _ _), le_max_left _ _⟩

theorem hi_append (s : Finset α) (a b : List α) :
    hi s (a ++ b) = max (hi s a + wt s b) (hi s b) := by
  induction a with
  | nil =>
      rw [List.nil_append, hi, zero_add,
        max_eq_right (bounds s b).2]
  | cons x a ih =>
      have shift (i j k : ℤ) :
          max i j + k = max (i + k) (j + k) := by
        rcases le_total i j with h | h
        · rw [max_eq_right h,
            max_eq_right (show i + k ≤ j + k by omega)]
        · rw [max_eq_left h,
            max_eq_left (show j + k ≤ i + k by omega)]
      simp only [List.cons_append, hi, wt, wt_append, ih,
        shift, add_assoc, max_assoc]

theorem safe_tail {s : Finset α} {x : α} {a : List α}
    (h : hi s (x :: a) = 0) :
    hi s a = 0 := by
  rw [hi] at h
  exact le_antisymm
    (le_trans (le_max_right _ _) h.le)
    (bounds s a).1

theorem safe_right {s : Finset α} {a b : List α}
    (h : hi s (a ++ b) = 0) :
    hi s b = 0 := by
  rw [hi_append] at h
  exact le_antisymm
    (le_trans (le_max_right _ _) h.le)
    (bounds s b).1

theorem front_left {s : Finset α} {a b : List α}
    (h : hi s (a ++ b) = wt s (a ++ b)) :
    hi s a = wt s a := by
  have e := (bounds s a).2
  rw [hi_append, wt_append] at h
  have hm := le_max_left (hi s a + wt s b) (hi s b)
  omega

theorem safe_cons {s : Finset α} {x : α} {a : List α}
    (hx : x ∉ s) (h : hi s a = 0) :
    hi s (x :: a) = 0 := by
  have b := (bounds s a).2
  rw [hi, wt, bit_neg hx, h]
  exact max_eq_right (by omega)

theorem safe_append_neg {s : Finset α} {x : α} {a : List α}
    (hx : x ∉ s) (h : hi s a = 0) :
    hi s (a ++ [x]) = 0 := by
  rw [hi_append, h, zero_add, max_eq_right (bounds s [x]).2]
  exact safe_cons hx rfl

theorem replace_neg {s : Finset α} {x y : α}
    (hx : x ∉ s) (hy : y ∉ s) (a b : List α) :
    hi s (a ++ x :: b) = hi s (a ++ y :: b) := by
  simp only [hi_append, hi, wt, bit_neg hx, bit_neg hy]

theorem width_pair (s : Finset α) (v u : α) :
    width s [v, u] = 0 ↔ v ∈ s ∧ u ∉ s := by
  by_cases hv : v ∈ s <;>
    by_cases hu : u ∈ s <;>
    simp only [width, hi, wt, bit, hv, hu, ite_true, ite_false] <;>
    decide

theorem Rot.weight {w t : List α} (h : Rot w t)
    (s : Finset α) : wt s w = wt s t := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  rw [wt_append, wt_append, add_comm]

def Cut (s : Finset α) (w : List α) (z : α) : Prop :=
  ∃ l r, w = l ++ z :: r ∧
    hi s l = 0 ∧ hi s r = wt s r

theorem hi_cut {s : Finset α} {l r : List α} {z : α}
    (hl : hi s l = 0) (hr : hi s r = wt s r) :
    hi s (l ++ z :: r) =
      max (bit s z + wt s r) (wt s r) := by
  rw [hi_append, hl, zero_add,
    max_eq_right (bounds s (z :: r)).2, hi, wt, hr]

theorem seek (s : Finset α) (w : List α)
    (h : hi s w ≠ 0) :
    ∃ z, z ∈ s ∧ Cut s w z := by
  induction w with
  | nil => exact (h rfl).elim
  | cons x a ih =>
      by_cases hc : x ∈ s ∧ hi s a = wt s a
      · exact ⟨x, hc.1, [], a, rfl, rfl, hc.2⟩
      have hn : hi s a ≠ 0 := by
        intro h0
        have b := (bounds s a).2
        rw [hi, wt, h0] at h
        have hp : 0 < bit s x + wt s a := by
          by_contra hle
          exact h (max_eq_right (by omega))
        by_cases hx : x ∈ s
        · rw [bit_pos hx] at hp
          exact hc ⟨hx, by omega⟩
        · rw [bit_neg hx] at hp
          omega
      obtain ⟨z, hz, l, r, e, hl, hr⟩ := ih hn
      subst a
      refine ⟨z, hz, x :: l, r, rfl, ?_, hr⟩
      have bl := (bounds s l).2
      by_cases hx : x ∈ s
      · have hne : wt s l ≠ 0 := by
          intro he
          apply hc
          refine ⟨hx, ?_⟩
          rw [hi_cut (z := z) hl hr, wt_append, wt,
            he, zero_add, bit_pos hz]
          exact max_eq_left (by omega)
        rw [hi, wt, bit_pos hx, hl]
        exact max_eq_right (by omega)
      · exact safe_cons hx hl

theorem gap {s : Finset α} {a m b : List α} {x y : α}
    (hl : hi s (a ++ x :: m) = 0)
    (hr : hi s (m ++ y :: b) = wt s (m ++ y :: b))
    (hy : y ∉ s) : False := by
  have hm : hi s m = 0 := safe_tail (safe_right hl)
  have bm := (bounds s m).2
  have bb := (bounds s b).2
  have ht : hi s b ≤ hi s (m ++ y :: b) := by
    rw [hi_append, hi]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  rw [hr, wt_append, wt, bit_neg hy] at ht
  omega

theorem restore_unique {s : Finset α} {w : List α} {x y : α}
    (hx : x ∉ s) (hy : y ∉ s)
    (cx : Cut s w x) (cy : Cut s w y) :
    x = y := by
  obtain ⟨a, b, ex, ha, hb⟩ := cx
  obtain ⟨c, d, ey, hc, hd⟩ := cy
  rcases splice (ex.symm.trans ey) with
    ⟨m, ec, eb⟩ | ⟨m, ea, ed⟩
  · cases m with
    | nil => exact (List.cons.inj eb).1
    | cons z m =>
        have e : b = m ++ y :: d := (List.cons.inj eb).2
        rw [ec] at hc
        rw [e] at hb
        exact (gap hc hb hy).elim
  · cases m with
    | nil => exact (List.cons.inj ed).1.symm
    | cons z m =>
        have e : d = m ++ x :: b := (List.cons.inj ed).2
        rw [ea] at ha
        rw [e] at hd
        exact (gap ha hd hx).elim

theorem cut_append {s : Finset α} {a b : List α} {z : α}
    (h : Cut s (a ++ b) z) :
    Cut s a z ∨ Cut s b z := by
  obtain ⟨l, r, e, hl, hr⟩ := h
  rcases splice e with ⟨m, el, eb⟩ | ⟨m, ea, er⟩
  · rw [el] at hl
    exact Or.inr ⟨m, r, eb, safe_right hl, hr⟩
  · cases m with
    | nil =>
        have eb : b = z :: r := er.symm
        exact Or.inr ⟨[], r, eb, rfl, hr⟩
    | cons t m =>
        obtain ⟨ez, em⟩ := List.cons.inj er
        subst t
        rw [em] at hr
        exact Or.inl ⟨l, m, ea, hl, front_left hr⟩

theorem cut_mem {s : Finset α} {w : List α} {z : α}
    (h : Cut s w z) : z ∈ w := by
  obtain ⟨l, r, rfl, _, _⟩ := h
  simp

def occ (z : α) : List α → ℕ
  | [] => 0
  | x :: a => (if z = x then 1 else 0) + occ z a

@[simp] theorem occ_append (z : α) (a b : List α) :
    occ z (a ++ b) = occ z a + occ z b := by
  induction a with
  | nil => simp [occ]
  | cons x a ih =>
      simp only [List.cons_append, occ, ih, Nat.add_assoc]

theorem occ_self (z : α) (a : List α) :
    occ z (z :: a) = 1 + occ z a := by
  simp [occ]

theorem present (z : α) (a : List α) :
    z ∈ a ↔ 0 < occ z a := by
  induction a with
  | nil => simp [occ]
  | cons x a ih =>
      rw [List.mem_cons, occ, ih]
      split
      · rename_i he
        exact iff_of_true (Or.inl he) (by omega)
      · rename_i he
        simp [he]

def Thin (w : List α) : Prop :=
  ∀ z, occ z w ≤ 1

theorem thin_of_nodup {w : List α} (h : w.Nodup) :
    Thin w := by
  induction w with
  | nil =>
      intro z
      simp [occ]
  | cons x a ih =>
      obtain ⟨hx, hd⟩ := List.nodup_cons.mp h
      intro z
      have h₁ := ih hd z
      rw [occ]
      split
      · rename_i e
        subst z
        have h₀ := mt (present x a).2 hx
        omega
      · rw [zero_add]
        exact h₁

theorem erase_unchanged {s : Finset α} {w : List α} {z : α}
    (h : z ∉ w) :
    wt (s.erase z) w = wt s w ∧
    hi (s.erase z) w = hi s w := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons x a ih =>
      have hx : x ≠ z := by
        intro e
        subst x
        exact h (by simp)
      have ha : z ∉ a := fun hm => h (List.mem_cons_of_mem _ hm)
      have hb : bit (s.erase z) x = bit s x := by
        simp [bit, Finset.mem_erase, hx]
      obtain ⟨hw, hh⟩ := ih ha
      simp [hi, wt, hb, hw, hh]

theorem flip {s : Finset α} {w : List α} {z : α}
    (hd : Thin w) (hz : z ∈ s) (c : Cut s w z) :
    Cut (s.erase z) w z ∧
    width (s.erase z) w = width s w := by
  obtain ⟨l, r, rfl, hl, hr⟩ := c
  have ho := hd z
  rw [occ_append, occ_self] at ho
  have hnl : z ∉ l := by
    intro h
    have := (present z l).mp h
    omega
  have hnr : z ∉ r := by
    intro h
    have := (present z r).mp h
    omega
  obtain ⟨wl, pl⟩ := erase_unchanged (s := s) hnl
  obtain ⟨wr, pr⟩ := erase_unchanged (s := s) hnr
  have hneg : z ∉ s.erase z := by simp
  have hl' : hi (s.erase z) l = 0 := pl.trans hl
  have hr' : hi (s.erase z) r = wt (s.erase z) r :=
    pr.trans (hr.trans wr.symm)
  refine ⟨⟨l, r, rfl, hl', hr'⟩, ?_⟩
  unfold width
  rw [hi_cut (z := z) hl' hr', hi_cut (z := z) hl hr]
  simp only [wt_append, wt, bit_neg hneg, bit_pos hz, wl, wr]
  rw [max_eq_right (show -1 + wt s r ≤ wt s r by omega),
    max_eq_left (show wt s r ≤ 1 + wt s r by omega)]
  omega

def Step (s : Finset α) (z : α) (w : List α) : Prop :=
  Thin w ∧ (z ∈ w → Cut s w z)

theorem step_append {s : Finset α} {z : α} {a b : List α}
    (h : Step s z (a ++ b)) :
    Step s z a ∧ Step s z b := by
  have da : Thin a := by
    intro t
    have ho := h.1 t
    rw [occ_append] at ho
    omega
  have db : Thin b := by
    intro t
    have ho := h.1 t
    rw [occ_append] at ho
    omega
  have dis : z ∈ a → z ∈ b → False := by
    intro ha hb
    have oa := (present z a).mp ha
    have ob := (present z b).mp hb
    have ho := h.1 z
    rw [occ_append] at ho
    omega
  constructor
  · refine ⟨da, ?_⟩
    intro ha
    rcases cut_append (h.2 (by simp [ha])) with ca | cb
    · exact ca
    · exact (dis ha (cut_mem cb)).elim
  · refine ⟨db, ?_⟩
    intro hb
    rcases cut_append (h.2 (by simp [hb])) with ca | cb
    · exact (dis (cut_mem ca) hb).elim
    · exact cb

theorem step_width {s : Finset α} {z : α} {w : List α}
    (hz : z ∈ s) (h : Step s z w) :
    width (s.erase z) w = width s w := by
  by_cases e : z ∈ w
  · exact (flip h.1 hz (h.2 e)).2
  · obtain ⟨hw, hh⟩ := erase_unchanged (s := s) e
    simp only [width, hw, hh]

theorem Rot.thin {w t : List α} (h : Rot w t)
    (hd : Thin w) : Thin t := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  intro z
  have e := hd z
  rw [occ_append] at e ⊢
  omega

theorem root_unique {w a b : List α} {x : α}
    (hd : Thin w) (ha : Rot w (x :: a)) (hb : Rot w (x :: b)) :
    a = b := by
  have d := ha.thin hd
  obtain ⟨l, r, e, f⟩ := ha.symm.trans hb
  cases l with
  | nil =>
      rw [List.append_nil] at f
      exact (List.cons.inj (e.trans f.symm)).2
  | cons i l =>
      cases r with
      | nil =>
          rw [List.append_nil] at e
          exact (List.cons.inj (e.trans f.symm)).2
      | cons j r =>
          have ea : a = l ++ j :: r := (List.cons.inj e).2
          have ej : x = j := (List.cons.inj f).1
          subst j
          have co := d x
          rw [ea, occ_self, occ_append, occ_self] at co
          omega

def Good (w : List α) (s : Finset α) (x : α) : Prop :=
  x ∉ s ∧ ∃ a, Rot w (x :: a) ∧ hi s a = 0

def Duo (w : List α) (s : Finset α) (x y : α) : Prop :=
  x ∉ s ∧ y ∉ s ∧
  ∃ a, Rot w (x :: y :: a) ∧ hi s a = 0

theorem good_mem {w : List α} {s : Finset α} {x : α}
    (h : Good w s x) : x ∈ w := by
  obtain ⟨_, a, hr, _⟩ := h
  exact (hr.mem x).mpr (by simp)

theorem good_safe {w a : List α} {s : Finset α} {x : α}
    (hd : Thin w) (g : Good w s x) (h : Rot w (x :: a)) :
    hi s a = 0 := by
  obtain ⟨_, b, hb, e⟩ := g
  rw [root_unique hd h hb]
  exact e

theorem duo_good {w : List α} {s : Finset α} {x y : α}
    (h : Duo w s x y) : Good w s x ∧ Good w s y := by
  obtain ⟨hx, hy, a, hr, ha⟩ := h
  have h' : Rot w (y :: (a ++ [x])) :=
    turn [x] (y :: a) hr
  exact ⟨⟨hx, y :: a, hr, safe_cons hy ha⟩,
    ⟨hy, a ++ [x], h', safe_append_neg hx ha⟩⟩

theorem duo_ne {w : List α} {s : Finset α} {x y : α}
    (hd : Thin w) (h : Duo w s x y) : x ≠ y := by
  intro e
  subst y
  obtain ⟨_, _, a, hr, _⟩ := h
  have ho := hr.thin hd x
  rw [occ_self, occ_self] at ho
  omega

theorem duo_asymm {w : List α} {s : Finset α} {x y : α}
    (hd : Thin w) (hl : 3 ≤ w.length)
    (h : Duo w s x y) (g : Duo w s y x) :
    False := by
  obtain ⟨_, _, a, hr, _⟩ := h
  obtain ⟨_, _, b, ht, _⟩ := g
  have h' : Rot w (y :: (a ++ [x])) :=
    turn [x] (y :: a) hr
  have e := root_unique hd h' ht
  cases a with
  | nil =>
      have len := hr.len
      simp only [List.length_cons, List.length_nil] at len
      omega
  | cons z a =>
      have ez : z = x := (List.cons.inj e).1
      subst z
      have ho := hr.thin hd x
      rw [occ_self, occ, occ_self] at ho
      omega

theorem triple {w a b c : List α} {s : Finset α} {x y z : α}
    (hd : Thin w) (hw : wt s w = -2)
    (gx : Good w s x) (gy : Good w s y) (gz : Good w s z)
    (hr : Rot w (x :: (a ++ y :: (b ++ z :: c)))) :
    False := by
  have ry : Rot w (y :: (b ++ z :: (c ++ x :: a))) := by
    have t := turn (x :: a) (y :: (b ++ z :: c)) hr
    simpa only [List.cons_append, List.append_assoc] using t
  have rz : Rot w (z :: (c ++ x :: (a ++ y :: b))) := by
    have t := turn (y :: b) (z :: (c ++ x :: a)) ry
    simpa only [List.cons_append, List.append_assoc] using t
  have sx := good_safe hd gx hr
  have sy := good_safe hd gy ry
  have sz := good_safe hd gz rz
  have sc : hi s c = 0 :=
    safe_tail (safe_right (safe_tail (safe_right sx)))
  have sa : hi s a = 0 :=
    safe_tail (safe_right (safe_tail (safe_right sy)))
  have sb : hi s b = 0 :=
    safe_tail (safe_right (safe_tail (safe_right sz)))
  have ba := (bounds s a).2
  have bb := (bounds s b).2
  have bc := (bounds s c).2
  rw [hr.weight s] at hw
  simp only [wt, wt_append, bit_neg gx.1,
    bit_neg gy.1, bit_neg gz.1] at hw
  omega

theorem cover {w : List α} {s : Finset α} {x y z : α}
    (hd : Thin w) (hw : wt s w = -2)
    (gx : Good w s x) (gy : Good w s y) (gz : Good w s z)
    (hne : x ≠ y) :
    z = x ∨ z = y := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  by_cases hzy : z = y
  · exact Or.inr hzy
  obtain ⟨a, hr, _⟩ := gx.2
  have my : y ∈ a := by
    have h := (hr.mem y).mp (good_mem gy)
    exact (List.mem_cons.mp h).resolve_left (Ne.symm hne)
  obtain ⟨l, r, e⟩ := split_mem my
  subst a
  have mz := (hr.mem z).mp (good_mem gz)
  have mz' := (List.mem_cons.mp mz).resolve_left hzx
  rcases List.mem_append.mp mz' with ml | mr
  · obtain ⟨u, v, e⟩ := split_mem ml
    subst l
    have hrot : Rot w (x :: (u ++ z :: (v ++ y :: r))) := by
      simpa only [List.cons_append, List.append_assoc] using hr
    exact (triple hd hw gx gz gy hrot).elim
  · have mm := (List.mem_cons.mp mr).resolve_left hzy
    obtain ⟨u, v, e⟩ := split_mem mm
    subst r
    exact (triple hd hw gx gy gz hr).elim

def Fits (w : List α) (s : Finset α) (p : α × α) : Prop :=
  (∀ x, Good w s x → p.1 = x ∨ p.2 = x) ∧
  (∀ x y, Duo w s x y → p = (x, y))

theorem fits_exists (w : List α) (s : Finset α) (d : α)
    (hd : Thin w) (hl : 3 ≤ w.length) (hw : wt s w = -2) :
    ∃ p, Fits w s p := by
  classical
  by_cases he : ∃ x y, Duo w s x y
  · obtain ⟨x, y, hxy⟩ := he
    obtain ⟨gx, gy⟩ := duo_good hxy
    have hn := duo_ne hd hxy
    refine ⟨(x, y), ?_, ?_⟩
    · intro z gz
      rcases cover hd hw gx gy gz hn with e | e
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · intro a b hab
      obtain ⟨ga, gb⟩ := duo_good hab
      have hn' := duo_ne hd hab
      rcases cover hd hw gx gy ga hn with ha | ha <;> subst a
      · rcases cover hd hw gx gy gb hn with hb | hb <;> subst b
        · exact (hn' rfl).elim
        · rfl
      · rcases cover hd hw gx gy gb hn with hb | hb <;> subst b
        · exact (duo_asymm hd hl hxy hab).elim
        · exact (hn' rfl).elim
  · have noDuo : ∀ x y, Duo w s x y → False :=
      fun x y h => he ⟨x, y, h⟩
    by_cases h2 : ∃ x y, Good w s x ∧ Good w s y ∧ x ≠ y
    · obtain ⟨x, y, gx, gy, hn⟩ := h2
      refine ⟨(x, y), ?_, fun a b h => (noDuo a b h).elim⟩
      intro z gz
      rcases cover hd hw gx gy gz hn with e | e
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · by_cases h1 : ∃ x, Good w s x
      · obtain ⟨x, gx⟩ := h1
        refine ⟨(x, x), ?_, fun a b h => (noDuo a b h).elim⟩
        intro z gz
        left
        by_contra hn
        exact h2 ⟨x, z, gx, gz, hn⟩
      · exact ⟨(d, d), fun z gz => (h1 ⟨z, gz⟩).elim,
          fun a b h => (noDuo a b h).elim⟩

def layout (r p : List α) (v u : α) (s : Finset α) : List α :=
  if width s p < width s r ∨ width s [v, u] = 0 then
    r ++ v :: u :: p
  else
    p ++ v :: u :: r

theorem layout_thin {w r p : List α} {x u v y : α}
    (hd : Thin w)
    (hr : Rot w (x :: u :: (r ++ v :: y :: p)))
    (s : Finset α) :
    Thin (layout r p v u s) := by
  intro z
  have ho := hr.thin hd z
  simp only [occ, occ_append] at ho
  unfold layout
  split <;> simp only [occ, occ_append] <;> omega

theorem block_widths {s : Finset α} {z u v : α}
    {a b : List α}
    (hz : z ∈ s) (h : Step s z (a ++ v :: u :: b)) :
    width (s.erase z) a = width s a ∧
    width (s.erase z) [v, u] = width s [v, u] ∧
    width (s.erase z) b = width s b := by
  have q := step_append (a := a) (b := v :: u :: b) h
  have t := step_append (a := [v, u]) (b := b) q.2
  exact ⟨step_width hz q.1, step_width hz t.1, step_width hz t.2⟩

theorem layout_stable {s : Finset α} {z u v : α}
    {r p : List α}
    (hz : z ∈ s)
    (h : Step s z (layout r p v u s)) :
    layout r p v u (s.erase z) = layout r p v u s := by
  unfold layout at h
  split at h
  · obtain ⟨er, em, ep⟩ := block_widths hz h
    unfold layout
    rw [er, em, ep]
  · obtain ⟨ep, em, er⟩ := block_widths hz h
    unfold layout
    rw [er, em, ep]

theorem balanced_width {s : Finset α} {u v : α} {a b : List α}
    (h : hi s (a ++ v :: u :: b) = 0)
    (e : wt s a + wt s b + bit s v + bit s u = 0) :
    width s a + bit s v + bit s u = width s b := by
  have t : wt s (a ++ v :: u :: b) = 0 := by
    simp only [wt_append, wt]
    omega
  have f := front_left (h.trans t.symm)
  have g : hi s b = 0 :=
    safe_tail (safe_tail (safe_right h))
  unfold width
  omega

theorem layout_balanced {s : Finset α} {u v : α} {r p : List α}
    (e : wt s r + wt s p + bit s v + bit s u = 0)
    (h : hi s (layout r p v u s) = 0) :
    (u ∉ s ∧ hi s (r ++ v :: u :: p) = 0) ∨
    (v ∉ s ∧ hi s (p ++ v :: u :: r) = 0) := by
  unfold layout at h
  split at h
  · rename_i c
    have t := balanced_width h e
    refine Or.inl ⟨?_, h⟩
    intro hu
    rcases c with c | c
    · rw [bit_pos hu] at t
      by_cases hv : v ∈ s
      · rw [bit_pos hv] at t
        omega
      · rw [bit_neg hv] at t
        omega
    · exact ((width_pair s v u).mp c).2 hu
  · rename_i c
    have e' : wt s p + wt s r + bit s v + bit s u = 0 := by
      omega
    have t := balanced_width h e'
    have le : width s r ≤ width s p :=
      le_of_not_gt (fun hlt => c (Or.inl hlt))
    refine Or.inr ⟨?_, h⟩
    intro hv
    by_cases hu : u ∈ s
    · rw [bit_pos hv, bit_pos hu] at t
      omega
    · exact c (Or.inr ((width_pair s v u).mpr ⟨hv, hu⟩))

def Plan (w : List α) (x y : α)
    (f : Finset α → List α) : Prop :=
  (∀ s, Thin (f s)) ∧
  (∀ s z, z ∈ s → Step s z (f s) → f (s.erase z) = f s) ∧
  (∀ s p, wt s w = -2 → x ∉ s → y ∉ s →
    Fits w s p → hi s (f s) = 0 →
    p.1 = x ∨ p.2 = y)

theorem plan_exists {w : List α} {x y : α}
    (hd : Thin w) (hx : x ∈ w) (hy : y ∈ w) :
    ∃ f, Plan w x y f := by
  obtain ⟨a, ha⟩ := root hx
  by_cases same : x = y
  · subst y
    refine ⟨fun _ => a, ?_, ?_, ?_⟩
    · intro _ z
      change occ z a ≤ 1
      have ho := ha.thin hd z
      simp only [occ] at ho
      omega
    · intro _ _ _ _
      rfl
    · intro s p _ hxs _ hp h
      exact hp.1 x ⟨hxs, a, ha, h⟩
  have my : y ∈ a :=
    (List.mem_cons.mp ((ha.mem y).mp hy)).resolve_left (Ne.symm same)
  obtain ⟨b, p, eb⟩ := split_mem my
  subst a
  cases b with
  | nil =>
      have hr : Rot w (x :: y :: p) := ha
      refine ⟨fun _ => p, ?_, ?_, ?_⟩
      · intro _ z
        change occ z p ≤ 1
        have ho := hr.thin hd z
        simp only [occ] at ho
        omega
      · intro _ _ _ _
        rfl
      · intro s t _ hxs hys ht h
        have e := ht.2 x y ⟨hxs, hys, p, hr, h⟩
        exact Or.inl (congrArg Prod.fst e)
  | cons u b =>
      rcases last_split b with e | ⟨r, v, e⟩
      · subst b
        have hr : Rot w (x :: u :: y :: p) := ha
        have hr' : Rot w (u :: y :: (p ++ [x])) :=
          turn [x] (u :: y :: p) hr
        refine ⟨fun _ => p ++ [u], ?_, ?_, ?_⟩
        · intro _ z
          change occ z (p ++ [u]) ≤ 1
          have ho := hr.thin hd z
          simp only [occ] at ho
          simp only [occ_append, occ]
          omega
        · intro _ _ _ _
          rfl
        · intro s t _ hxs hys ht h
          change hi s (p ++ [u]) = 0 at h
          have hu0 : hi s [u] = 0 := safe_right h
          have hu : u ∉ s := by
            intro hm
            have hle := (bounds s [u]).2
            rw [hu0, wt, bit_pos hm, wt] at hle
            omega
          have ex : hi s (p ++ u :: []) = hi s (p ++ x :: []) :=
            replace_neg hu hxs p []
          have e' := ht.2 u y ⟨hu, hys, p ++ [x], hr',
            ex.symm.trans h⟩
          exact Or.inr (congrArg Prod.snd e')
      · subst b
        have hr : Rot w (x :: u :: (r ++ v :: y :: p)) := by
          simpa only [List.cons_append, List.append_assoc,
            List.nil_append] using ha
        have hr' : Rot w (v :: y :: (p ++ x :: u :: r)) :=
          turn (x :: u :: r) (v :: y :: p) hr
        refine ⟨layout r p v u, layout_thin hd hr, ?_, ?_⟩
        · intro s z hz h
          exact layout_stable hz h
        · intro s t hw hxs hys ht h
          rw [hr.weight s] at hw
          simp only [wt, wt_append, bit_neg hxs, bit_neg hys] at hw
          have total :
              wt s r + wt s p + bit s v + bit s u = 0 := by
            omega
          rcases layout_balanced total h with ⟨hu, h0⟩ | ⟨hv, h0⟩
          · have ex :
                hi s (r ++ v :: u :: p) =
                hi s (r ++ v :: y :: p) := by
              simp only [hi_append, hi, wt, bit_neg hu, bit_neg hys]
            have et := ht.2 x u
              ⟨hxs, hu, r ++ v :: y :: p, hr, ex.symm.trans h0⟩
            exact Or.inl (congrArg Prod.fst et)
          · have ex :
                hi s (p ++ v :: u :: r) =
                hi s (p ++ x :: u :: r) :=
              replace_neg hv hxs p (u :: r)
            have et := ht.2 v y
              ⟨hv, hys, p ++ x :: u :: r, hr', ex.symm.trans h0⟩
            exact Or.inr (congrArg Prod.snd et)

theorem code_exists (w : List α) (d : α)
    (hd : Thin w) (hl : 3 ≤ w.length)
    (hall : ∀ x : α, x ∈ w) :
    ∃ (p : Finset α → α × α)
      (g : α → α → Finset α → α),
    ∀ (s : Finset α) (x y : α),
      wt s w = -2 → x ∉ s → y ∉ s →
      (p s).1 = x ∨ (p s).2 = y ∨
        ∃ z ∈ s, g x y (s.erase z) = z := by
  classical
  let p : Finset α → α × α := fun s =>
    if h : wt s w = -2 then
      (fits_exists w s d hd hl h).choose
    else (d, d)
  have hp (s : Finset α) (h : wt s w = -2) :
      Fits w s (p s) := by
    unfold p
    split
    · rename_i h'
      exact (fits_exists w s d hd hl h').choose_spec
    · rename_i h'
      exact (h' h).elim
  have hf (x y : α) : ∃ f, Plan w x y f :=
    plan_exists hd (hall x) (hall y)
  let f : α → α → Finset α → List α :=
    fun x y => (hf x y).choose
  have hplan (x y : α) : Plan w x y (f x y) :=
    (hf x y).choose_spec
  let g : α → α → Finset α → α := fun x y t =>
    if h : ∃ z, z ∉ t ∧ Cut t (f x y t) z then h.choose else d
  refine ⟨p, g, ?_⟩
  intro s x y hw hx hy
  obtain ⟨thin, stable, finish⟩ := hplan x y
  by_cases h0 : hi s (f x y s) = 0
  · rcases finish s (p s) hw hx hy (hp s hw) h0 with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · obtain ⟨z, hz, c⟩ := seek s (f x y s) h0
    have st : Step s z (f x y s) :=
      ⟨thin s, fun _ => c⟩
    have hstable := stable s z hz st
    have cz : Cut (s.erase z) (f x y (s.erase z)) z := by
      rw [hstable]
      exact (flip (thin s) hz c).1
    have hn : z ∉ s.erase z := by simp
    have he : ∃ a, a ∉ s.erase z ∧
        Cut (s.erase z) (f x y (s.erase z)) a :=
      ⟨z, hn, cz⟩
    refine Or.inr (Or.inr ⟨z, hz, ?_⟩)
    unfold g
    split
    · rename_i he'
      exact restore_unique he'.choose_spec.1 hn he'.choose_spec.2 cz
    · rename_i he'
      exact (he' he).elim

theorem weight_filter (s : Finset α) (a : List α) :
    wt s a =
      2 * ((a.filter fun x => decide (x ∈ s)).length : ℤ) -
      (a.length : ℤ) := by
  induction a with
  | nil => simp [wt]
  | cons x a ih =>
      by_cases hx : x ∈ s <;>
        simp [wt, bit, hx, ih] <;>
        omega

theorem full_weight [Fintype α] (s : Finset α) :
    wt s (Finset.univ : Finset α).toList =
      2 * (s.card : ℤ) - (Fintype.card α : ℤ) := by
  let a := (Finset.univ : Finset α).toList
  let b := a.filter fun x => decide (x ∈ s)
  have ha : a.Nodup := Finset.nodup_toList _
  have hb : b.Nodup := ha.filter _
  have es : b.toFinset = s := by
    ext x
    simp [b, a]
  have ec : b.length = s.card := by
    rw [← es]
    exact (List.toFinset_card_of_nodup hb).symm
  have el : a.length = Fintype.card α := by
    simp [a]
  change wt s a = _
  rw [weight_filter]
  change 2 * (b.length : ℤ) - (a.length : ℤ) = _
  rw [ec, el]

end Word

theorem explicit_strategy_winning {n q : ℕ}
    (hn : 3 ≤ n) (hq : q = 2 * n - 2) :
    ∃ s : Strategy (completeGraphMinusEdge n) q,
      s.IsWinning := by
  classical
  let G := completeGraphMinusEdge n
  let d : Fin q := ⟨0, by omega⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let I : Fin (n - 2) → Fin n :=
    fun i => ⟨i.val + 2, by omega⟩
  have hI (i : Fin (n - 2)) : 2 ≤ (I i).val := by
    change 2 ≤ i.val + 2
    omega
  have injI : Function.Injective I := by
    intro i j h
    apply Fin.ext
    have e := congrArg Fin.val h
    change i.val + 2 = j.val + 2 at e
    omega
  let w := (Finset.univ : Finset (Fin q)).toList
  have hd : Word.Thin w :=
    Word.thin_of_nodup (Finset.nodup_toList _)
  have hwlen : w.length = q := by
    simp [w]
  have hl : 3 ≤ w.length := by
    omega
  have hall (x : Fin q) : x ∈ w := by
    simp [w]
  obtain ⟨p, g, code⟩ := Word.code_exists w d hd hl hall
  let read (v : Fin n) (f : G.neighborSet v → Fin q)
      (u : Fin n) : Fin q :=
    if h : G.Adj v u then f ⟨u, h⟩ else d
  let seen (v : Fin n) (f : G.neighborSet v → Fin q) :
      Finset (Fin q) :=
    ((Finset.univ : Finset (Fin (n - 2))).filter
      (fun i => I i ≠ v)).image (fun i => read v f (I i))
  let s : Strategy G q := fun v f =>
    if v.val = 0 then (p (seen v f)).1
    else if v.val = 1 then (p (seen v f)).2
    else g (read v f a) (read v f b) (seen v f)
  refine ⟨s, ?_⟩
  intro c hc
  let obs (v : Fin n) : G.neighborSet v → Fin q :=
    fun u => c u
  have actual (v u : Fin n) (h : G.Adj v u) :
      read v (obs v) u = c u := by
    unfold read
    split
    · rfl
    · rename_i h'
      exact (h' h).elim
  let S := (Finset.univ : Finset (Fin (n - 2))).image
    (fun i => c (I i))
  have memS (z : Fin q) : z ∈ S ↔ ∃ i, c (I i) = z := by
    simp [S]
  have injC : Function.Injective (fun i => c (I i)) := by
    intro i j e
    by_contra h
    have hne : I i ≠ I j := fun he => h (injI he)
    exact hc (I i) (I j) (clique_adj (hI i) hne) e
  have cardS : S.card = n - 2 := by
    unfold S
    rw [Finset.card_image_of_injective _ injC]
    simp
  have weight : Word.wt S w = -2 := by
    unfold w
    rw [Word.full_weight, cardS, Fintype.card_fin]
    omega
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have outside (v : Fin n) (hv : v.val < 2) : c v ∉ S := by
    intro h
    obtain ⟨i, e⟩ := (memS (c v)).mp h
    exact hc v (I i) ((twin_adj hv).2 (hI i)) e.symm
  have spec (v : Fin n) (z : Fin q) :
      z ∈ seen v (obs v) ↔
        ∃ i, I i ≠ v ∧ c (I i) = z := by
    simp only [seen, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, e⟩
      have adj : G.Adj v (I i) :=
        (clique_adj (hI i) hi).symm
      rw [actual v (I i) adj] at e
      exact ⟨i, hi, e⟩
    · rintro ⟨i, hi, e⟩
      have adj : G.Adj v (I i) :=
        (clique_adj (hI i) hi).symm
      exact ⟨i, hi, (actual v (I i) adj).trans e⟩
  have twin_view (v : Fin n) (hv : v.val < 2) :
      seen v (obs v) = S := by
    ext z
    rw [spec, memS]
    constructor
    · rintro ⟨i, _, e⟩
      exact ⟨i, e⟩
    · rintro ⟨i, e⟩
      refine ⟨i, ?_, e⟩
      intro hi
      have he := congrArg Fin.val hi
      have hi' := hI i
      omega
  have hca := outside a (by omega)
  have hcb := outside b (by omega)
  rcases code S (c a) (c b) weight hca hcb with
    h0 | h1 | ⟨z, hz, hg⟩
  · refine ⟨a, ?_⟩
    change (p (seen a (obs a))).1 = c a
    rw [twin_view a (by omega)]
    exact h0
  · refine ⟨b, ?_⟩
    change (p (seen b (obs b))).2 = c b
    rw [twin_view b (by omega)]
    exact h1
  · obtain ⟨i, ei⟩ := (memS z).mp hz
    have hv := hI i
    have hia : I i ≠ a := by
      intro h
      have h' := congrArg Fin.val h
      omega
    have hib : I i ≠ b := by
      intro h
      have h' := congrArg Fin.val h
      omega
    have ra := actual (I i) a (clique_adj hv hia)
    have rb := actual (I i) b (clique_adj hv hib)
    have view : seen (I i) (obs (I i)) = S.erase z := by
      ext t
      rw [spec, Finset.mem_erase, memS]
      constructor
      · rintro ⟨j, hj, ej⟩
        refine ⟨?_, j, ej⟩
        intro et
        have ec : c (I j) = c (I i) :=
          ej.trans (et.trans ei.symm)
        exact hj (congrArg I (injC ec))
      · rintro ⟨ht, j, ej⟩
        refine ⟨j, ?_, ej⟩
        intro he
        exact ht (ej.symm.trans ((congrArg c he).trans ei))
    have e0 : (I i).val ≠ 0 := by omega
    have e1 : (I i).val ≠ 1 := by omega
    refine ⟨I i, ?_⟩
    change s (I i) (obs (I i)) = c (I i)
    simp only [s, e0, e1, ite_false, ra, rb, view]
    exact hg.trans ei.symm

theorem same_layer_upper {n q : ℕ}
    (hn : 3 ≤ n) (hq : 2 * n - 1 ≤ q)
    (s : Strategy (completeGraphMinusEdge n) q) :
    ¬s.IsWinning := by
  classical
  intro hw
  let G := completeGraphMinusEdge n
  let slot (v : Fin n) : Fin q :=
    ⟨v.val - 1, by omega⟩
  let spare (v : Fin n) (i : Fin (n + 1)) : Fin q :=
    ⟨if i.val = 0 then v.val - 1 else n - 2 + i.val, by
      split <;> omega⟩
  let move (v : Fin n) (i : Fin (n + 1)) :=
    Equiv.swap (slot v) (spare v i)
  have slot_ne {v u : Fin n} (h : G.Adj v u) :
      slot u ≠ slot v := by
    obtain ⟨hne, hsum⟩ := (adj_iff v u).mp h
    have hvu : v.val ≠ u.val := fun e => hne (Fin.ext e)
    intro he
    have e := congrArg Fin.val he
    change u.val - 1 = v.val - 1 at e
    omega
  have spare_val (v : Fin n) (i : Fin (n + 1)) :
      (spare v i).val =
        if i.val = 0 then v.val - 1 else n - 2 + i.val :=
    rfl
  have spare_inj (v : Fin n) : Function.Injective (spare v) := by
    intro i j e
    apply Fin.ext
    have ev := congrArg Fin.val e
    rw [spare_val, spare_val] at ev
    split at ev <;> split at ev <;> omega
  have visible {v u : Fin n} (h : G.Adj v u)
      (i : Fin (n + 1)) :
      move v i (slot u) = slot u := by
    have h₁ := slot_ne h
    have h₂ : slot u ≠ spare v i := by
      intro e
      have ev := congrArg Fin.val e
      rw [spare_val] at ev
      change u.val - 1 = _ at ev
      split at ev
      · exact h₁ (Fin.ext ev)
      · omega
    exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
  let col (p : Equiv.Perm (Fin q)) (v : Fin n) :=
    p (slot v)
  have proper (p : Equiv.Perm (Fin q)) :
      ∀ v u, G.Adj v u → col p v ≠ col p u := by
    intro v u h he
    exact slot_ne h (p.injective he.symm)
  let hit (p : Equiv.Perm (Fin q)) (v : Fin n) : Prop :=
    s v (fun u => col p u) = col p v
  have wins (p : Equiv.Perm (Fin q)) : ∃ v, hit p v :=
    hw (col p) (proper p)
  let pick (p : Equiv.Perm (Fin q)) := (wins p).choose
  have picked (p : Equiv.Perm (Fin q)) : hit p (pick p) :=
    (wins p).choose_spec
  have recover (p r : Equiv.Perm (Fin q)) (v : Fin n)
      (i j : Fin (n + 1))
      (hp : hit p v) (hr : hit r v)
      (he : (move v i).trans p = (move v j).trans r) :
      p = r ∧ i = j := by
    have same_view :
        (fun u : G.neighborSet v => col p u) =
        (fun u : G.neighborSet v => col r u) := by
      funext u
      have hu : G.Adj v u.val := u.property
      have e := congrArg
        (fun t : Equiv.Perm (Fin q) => t (slot u.val)) he
      change p (move v i (slot u.val)) =
        r (move v j (slot u.val)) at e
      rw [visible hu i, visible hu j] at e
      exact e
    have same_color : p (slot v) = r (slot v) := by
      unfold hit at hp hr
      exact hp.symm.trans ((congrArg (s v) same_view).trans hr)
    have ij : i = j := by
      apply spare_inj v
      apply ((move v i).trans p).injective
      calc
        ((move v i).trans p) (spare v i) = p (slot v) := by
          simp [move]
        _ = r (slot v) := same_color
        _ = ((move v j).trans r) (spare v j) := by
          simp [move]
        _ = ((move v i).trans p) (spare v j) := by
          rw [he]
    subst j
    refine ⟨?_, rfl⟩
    apply Equiv.ext
    intro t
    obtain ⟨a, ha⟩ := (move v i).surjective t
    have e := congrArg (fun f : Equiv.Perm (Fin q) => f a) he
    change p (move v i a) = r (move v i a) at e
    rw [ha] at e
    exact e
  let encode :
      Equiv.Perm (Fin q) × Fin (n + 1) →
      Equiv.Perm (Fin q) × Fin n :=
    fun t => ((move (pick t.1) t.2).trans t.1, pick t.1)
  have hinj : Function.Injective encode := by
    rintro ⟨p, i⟩ ⟨r, j⟩ h
    have he :
        (move (pick p) i).trans p =
          (move (pick r) j).trans r :=
      congrArg Prod.fst h
    have hv : pick p = pick r := congrArg Prod.snd h
    have hr : hit r (pick p) := by
      rw [hv]
      exact picked r
    rw [← hv] at he
    obtain ⟨ep, ei⟩ := recover p r (pick p) i j (picked p) hr he
    exact Prod.ext ep ei
  let _ : Fintype (Equiv.Perm (Fin q)) :=
    Fintype.ofInjective
      (fun p : Equiv.Perm (Fin q) => (p : Fin q → Fin q))
      (by
        intro p r h
        apply Equiv.ext
        intro x
        exact congrFun h x)
  have le := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at le
  have pos : 0 < Fintype.card (Equiv.Perm (Fin q)) :=
    Fintype.card_pos
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) pos).not_ge le

theorem winning_bound {n q : ℕ} (hn : 3 ≤ n)
    (h : ∃ s : Strategy (completeGraphMinusEdge n) q,
      s.IsWinning) :
    q ≤ 2 * n - 2 := by
  obtain ⟨s, hs⟩ := h
  by_contra hq
  have e : 2 * n - 1 ≤ q := by omega
  exact same_layer_upper hn e s hs

theorem winning_bddAbove (n : ℕ) (hn : 3 ≤ n) :
    BddAbove {q | ∃ s : Strategy (completeGraphMinusEdge n) q,
      s.IsWinning} := by
  refine ⟨2 * n - 2, ?_⟩
  intro q hq
  exact winning_bound hn hq

theorem properHatGuessingNumber_eq (n : ℕ) (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) =
      2 * n - 2 := by
  let A : Set ℕ :=
    {q | ∃ s : Strategy (completeGraphMinusEdge n) q,
      s.IsWinning}
  have member : 2 * n - 2 ∈ A :=
    explicit_strategy_winning hn rfl
  have bounded : BddAbove A := winning_bddAbove n hn
  change sSup A = 2 * n - 2
  apply le_antisymm
  · apply csSup_le
    · exact ⟨2 * n - 2, member⟩
    · intro q hq
      exact winning_bound hn hq
  · exact le_csSup bounded member


end ProperHatGuessing
