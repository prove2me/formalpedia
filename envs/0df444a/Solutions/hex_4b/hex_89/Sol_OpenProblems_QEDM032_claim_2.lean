-- Prove2me | solution 2 for OpenProblems.QEDM032.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-02T19:34:41.974811+00:00
-- url     : https://prove2.me/submissions/4cd02362-a594-4618-ac7e-b42c236ba65a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Theorems.hex_77.hex_33.Thm_OpenProblems_QEDM032_thin_prod_offline_beyond

/-!
QED-M032: beyond the `D ≤ N^{0.172}` wall for thin matrix products.

The target `Claim` asks for some `ε > ln 4 / (5 ln 5)` that is *good*: requested entries
of an `N × D` by `D × N` integer product with `D ≤ N^ε` are computable in `O(N²/D^γ)`
time, `γ > 0`.

Tomar (*Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?*,
Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1) proves the
*offline* thin-product theorem for every `ε < εex = 0.17843…`, which is strictly beyond
`ln 4 / (5 ln 5) = 0.17227…`.  The child `thin_prod_offline_beyond` is that theorem in the
platform's word-RAM model, stated for every `ε ≤ 0.17843`; it also covers the trivial case
`D = 1`, which the paper omits but which costs at most `N²` steps.

The parent proof supplies the numerical comparison and instantiates the threshold at
`ε = 0.17843`.
-/

theorem solution : OpenProblems.QEDM032.Claim := by
  have hnum : Real.log 4 / (5 * Real.log 5) < 17843 / 100000 := by
    have h7 : Real.log 4 / (5 * Real.log 5) < 7 / 40 := by
      have h : (4 : ℝ) ^ 8 < 5 ^ 7 := by norm_num
      have hlog : Real.log ((4 : ℝ) ^ 8) < Real.log ((5 : ℝ) ^ 7) :=
        Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at hlog
      norm_num at hlog
      have hlog' : Real.log 4 < (7 / 8 : ℝ) * Real.log 5 := by linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * Real.log 5)]
      calc Real.log 4 < (7 / 8 : ℝ) * Real.log 5 := hlog'
        _ = (7 / 40 : ℝ) * (5 * Real.log 5) := by ring
    have h2 : (7 : ℝ) / 40 < 17843 / 100000 := by norm_num
    linarith
  exact ⟨17843 / 100000, hnum,
    OpenProblems.QEDM032.thin_prod_offline_beyond (17843 / 100000) le_rfl⟩
