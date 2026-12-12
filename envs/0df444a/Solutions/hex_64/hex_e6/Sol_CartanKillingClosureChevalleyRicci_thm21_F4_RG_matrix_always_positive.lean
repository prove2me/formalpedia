-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm21_F4_RG_matrix_always_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:21:23.393198+00:00
-- url     : https://prove2.me/submissions/a07a21ed-f886-4785-ab6a-cb1d2696635c

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3
theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    let M := mat_F4_RG a b
    let D := (a ^ 2 + 4 * b ^ 2) * (3 * a ^ 2 + 4 * b ^ 2)
    M.tr = 108 * (a ^ 6) + 795 * (a ^ 5 * b) + 1260 * (a ^ 4 * b ^ 2) + 5004 * (a ^ 3 * b ^ 3)
        + 2308 * (a ^ 2 * b ^ 4) + 5760 * (a * b ^ 5) + 592 * (b ^ 6) ∧
    M.det = 12 * D * b * a * (9 * (a ^ 6) + 3474 * (a ^ 5 * b) + 4173 * (a ^ 4 * b ^ 2)
        + 23112 * (a ^ 3 * b ^ 3) + 16580 * (a ^ 2 * b ^ 4) + 27648 * (a * b ^ 5) + 14208 * (b ^ 6)) ∧
    0 < M.tr ∧ 0 < M.det := by
  intro M D
  have h1 : M.tr = 108 * (a ^ 6) + 795 * (a ^ 5 * b) + 1260 * (a ^ 4 * b ^ 2) + 5004 * (a ^ 3 * b ^ 3)
        + 2308 * (a ^ 2 * b ^ 4) + 5760 * (a * b ^ 5) + 592 * (b ^ 6) := by
    simp only [M, Mat2.tr, mat_F4_RG]; ring
  have h2 : M.det = 12 * D * b * a * (9 * (a ^ 6) + 3474 * (a ^ 5 * b) + 4173 * (a ^ 4 * b ^ 2)
        + 23112 * (a ^ 3 * b ^ 3) + 16580 * (a ^ 2 * b ^ 4) + 27648 * (a * b ^ 5) + 14208 * (b ^ 6)) := by
    simp only [M, D, Mat2.det, mat_F4_RG]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]; positivity
  · rw [h2]; positivity
