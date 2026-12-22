module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# Exact Proper Hat Guessing Number of the Complete Graph Minus an Edge (`HG_P(K_n - e) = 2n - 2`)

Standalone human-auditable statement surface resolving Problem 7.4 of S. Adriaensen, P. Bentley,
A. Bishnoi, W. Cames van Batenburg, M. Kreiger, L. van der Kuil, S. Mandal, A. Ramachandran, and
J. Tuite (*Hat guessing with proper colorings*, `arXiv:2603.04909`, March 2026), using the exact
definitions of `FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean`:

1. `completeGraphMinusEdge_winning_exists`: for every `n ≥ 3`, there exists a winning proper hat
   guessing strategy on `K_n - e` against `2n - 2` colours.
2. `completeGraphMinusEdge_winning_le`: for every `n ≥ 3` and every `q`, if a winning proper hat
   guessing strategy exists on `K_n - e` against `q` colours, then `q ≤ 2n - 2`.
3. `properHatGuessingNumber_completeGraphMinusEdge`: for every `n ≥ 3`,
   `properHatGuessingNumber (completeGraphMinusEdge n) = 2 * n - 2`.
-/

namespace ProperHatGuessing

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- The complete graph on `n` vertices minus the edge between vertices `0` and `1`: two distinct
vertices are adjacent unless their labels add up to `1`. -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a.val + b.val ≠ 1

/-- **Constructive Winning Strategy at `2n - 2` Colours**: for every `n ≥ 3`, the players have a
winning strategy in the proper hat guessing game on `K_n - e` with `q = 2n - 2` colours. -/
theorem completeGraphMinusEdge_winning_exists {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Strategy (completeGraphMinusEdge n) (2 * n - 2), s.IsWinning := by
  sorry

/-- **Sharp Upper Bound (`q ≤ 2n - 2`)**: for every `n ≥ 3`, no winning proper hat guessing
strategy exists on `K_n - e` for any palette size `q > 2n - 2`. -/
theorem completeGraphMinusEdge_winning_le {n q : ℕ} (hn : 3 ≤ n)
    (h : ∃ s : Strategy (completeGraphMinusEdge n) q, s.IsWinning) :
    q ≤ 2 * n - 2 := by
  sorry

/-- **Resolution of Problem 7.4 (`arXiv:2603.04909`)**: for every `n ≥ 3`, the proper hat guessing
number of `K_n - e` equals `2n - 2`. -/
theorem properHatGuessingNumber_completeGraphMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) = 2 * n - 2 := by
  sorry

end ProperHatGuessing
