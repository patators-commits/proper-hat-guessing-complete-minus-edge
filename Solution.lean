module

public import ProperHatGuessing

@[expose] public section

/-!
# Proved Solution Surface

Exports the complete machine-checked proofs for every theorem declared in `Challenge.lean`,
using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace ProperHatGuessing

theorem completeGraphMinusEdge_winning_exists {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Strategy (completeGraphMinusEdge n) (2 * n - 2), s.IsWinning :=
  explicit_strategy_winning hn rfl

theorem completeGraphMinusEdge_winning_le {n q : ℕ} (hn : 3 ≤ n)
    (h : ∃ s : Strategy (completeGraphMinusEdge n) q, s.IsWinning) :
    q ≤ 2 * n - 2 :=
  winning_bound hn h

theorem properHatGuessingNumber_completeGraphMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) = 2 * n - 2 :=
  properHatGuessingNumber_eq n hn

end ProperHatGuessing
