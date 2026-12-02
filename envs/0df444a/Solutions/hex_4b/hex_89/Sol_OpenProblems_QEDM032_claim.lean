-- Prove2me | solution 1 for OpenProblems.QEDM032.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T23:04:30.0749+00:00
-- url     : https://prove2.me/submissions/89c60c97-f63c-4668-8fc4-d196c04bfeaf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS
import Theorems.hex_8f.hex_af.Thm_OpenProblems_QEDM032_thin_query_beyond
import Theorems.hex_1c.hex_cc.Thm_OpenProblems_QEDM032_thin_query_to_batch

/-!
QED-M032: beyond the `D ≤ N^{0.172}` wall for thin matrix products.

The target `Claim` asks for some `ε > ln 4 / (5 ln 5)` that is *good*: requested entries
of an `N × D` by `D × N` integer product with `D ≤ N^ε` are computable in `O(N²/D^γ)`
time, `γ > 0`.

The proof is a reduction to the data-structure form of the matrix theorem:

* `thin_query_beyond` — there is a new threshold `ε > ln 4 / (5 ln 5)` and a thin-product
  data structure with preprocessing `O(N²/D^γp)` and total query time `O(|W| · D^γq)`,
  `γq < 1/2` (the open algorithmic content);
* `thin_query_to_batch` — such a data structure yields `Good ε` (Majdoddin's passage from
  Theorem 24 to Theorem 25, with one query per wanted entry).

No `sorry` occurs in this file; the two imported theorems are the published open children.
-/

/-- QED-M032: some `ε` strictly beyond `ln 4 / (5 ln 5)` is good. -/
theorem solution : OpenProblems.QEDM032.Claim := by
  obtain ⟨ε, γp, γq, hε, hε', hds⟩ := OpenProblems.QEDM032.thin_query_beyond
  exact ⟨ε, hε, OpenProblems.QEDM032.thin_query_to_batch ε γp γq hε' hds⟩
