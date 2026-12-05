-- Prove2me | solution 1 for Helfgott.etaPlus_sq_log_six_pieces_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T11:20:18.509762+00:00
-- url     : https://prove2.me/submissions/cca1c25b-3afd-4ec6-8358-38bfb08d6db4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_df.hex_5b.Thm_Helfgott_etaPlus_sq_log_analytic_decomp_book
import Theorems.hex_5f.hex_60.Thm_Helfgott_etaPlus_sq_log_main_coeffs_of_decomp_book
import Theorems.hex_84.hex_18.Thm_Helfgott_etaPlus_sq_log_error_coeffs_of_decomp_book
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib

open Real MeasureTheory
open scoped BigOperators Classical

theorem solution {x : ℝ} (hx : (1 : ℝ) ≤ x) :
  ∃ A B C0 C1 Q0 Q1 : ℝ,
    (∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1 ∧
    0.640205997 ≤ A ∧ A ≤ 0.640205998 ∧
    -0.02109479 ≤ B ∧ B ≤ -0.02109477 ∧
    |C0| ≤ (6069 : ℝ) / 16000000000 ∧
    |C1| ≤ (743 : ℝ) / 8000000000 ∧
    0 ≤ Q0 ∧ Q0 ≤ (23 : ℝ) / 200000000 ∧
    |Q1| ≤ (851 : ℝ) / 10000000000 := by
  let h := Helfgott.etaPlus_sq_log_analytic_decomp_book hx
  let A := Classical.choose h
  let B := Classical.choose (Classical.choose_spec h)
  let C0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let C1 := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec h)))
  let Q0 := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h))))
  let Q1 := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))))
  rcases Helfgott.etaPlus_sq_log_main_coeffs_of_decomp_book h with
    ⟨hmA1, hmA2, hmB1, hmB2⟩
  rcases Helfgott.etaPlus_sq_log_error_coeffs_of_decomp_book h with
    ⟨heC0, heC1, heQ0a, heQ0b, heQ1⟩
  refine ⟨A, B, C0, C1, Q0, Q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [A, B, C0, C1, Q0, Q1, h] using
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec h))))))
  · simpa [A] using hmA1
  · simpa [A] using hmA2
  · simpa [B] using hmB1
  · simpa [B] using hmB2
  · simpa [C0] using heC0
  · simpa [C1] using heC1
  · simpa [Q0] using heQ0a
  · simpa [Q0] using heQ0b
  · simpa [Q1] using heQ1
