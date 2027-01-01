# Exact Proper Hat Guessing Number of the Complete Graph Minus an Edge (`HG_P(K_n - e) = 2n - 2`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25633691.svg)](https://doi.org/10.5281/zenodo.25633691)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization resolving **Problem 7.4** of S. Adriaensen, P. Bentley, A. Bishnoi, W. Cames van Batenburg, M. Kreiger, L. van der Kuil, S. Mandal, A. Ramachandran, and J. Tuite (*Hat guessing with proper colorings*, [`arXiv:2603.04909`](https://arxiv.org/abs/2603.04909), March 2026), using the exact definitions of [`FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean).

Adriaensen et al. proved `2n - 3 ≤ HG_P(K_n - e) ≤ 2n - 2` for `n ≥ 3` and asked which value holds (Problem 7.4). This package establishes that **`HG_P(K_n - e) = 2n - 2` for every `n ≥ 3`**: it improves on the `2n - 3` lower bound of Adriaensen et al. via an explicit constructive `2n - 2` winning strategy (using cyclic word weight cuts coupling the two non-adjacent twin vertices with the `(n - 2)`-clique), independently re-proves their `2n - 2` upper bound via a self-contained permutation-transposition injection ruling out `q ≥ 2n - 1`, and combines both directions to evaluate `properHatGuessingNumber (completeGraphMinusEdge n) = 2 * n - 2` (with broader external priority beyond `arXiv:2603.04909` and Formal Conjectures unknown).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ProperHatGuessing.completeGraphMinusEdge_winning_exists`** — for every `n ≥ 3`, `∃ s : Strategy (completeGraphMinusEdge n) (2 * n - 2), s.IsWinning`.
2. **`ProperHatGuessing.completeGraphMinusEdge_winning_le`** — for every `n ≥ 3` and `q`, `(∃ s : Strategy (completeGraphMinusEdge n) q, s.IsWinning) → q ≤ 2 * n - 2`.
3. **`ProperHatGuessing.properHatGuessingNumber_completeGraphMinusEdge`** — for every `n ≥ 3`, `properHatGuessingNumber (completeGraphMinusEdge n) = 2 * n - 2`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `ProperHatGuessing/Defs.lean` — shared definitions matching `Challenge.lean` and `FormalConjectures` verbatim.
- `ProperHatGuessing/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `ProperHatGuessing.lean` — top-level module re-exporting definitions and proofs.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
