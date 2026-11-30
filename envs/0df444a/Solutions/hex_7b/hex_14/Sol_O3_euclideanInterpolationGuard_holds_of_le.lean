-- Prove2me | solution 1 for O3.euclideanInterpolationGuard_holds_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:36:44.638103+00:00
-- url     : https://prove2.me/submissions/f062bd60-230d-472e-adca-2bd12e1151c5

import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Theorems.hex_39.hex_ea.Thm_O3_euclidean_interpolation_of_smooth_convex
import Theorems.hex_56.hex_30.Thm_O3_interpolationGuard_holds_iff


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    {d : ℕ} (P : AdmissibleInstance d 2) {M : ℝ}
    (hM : 0 < M) (hLM : P.L ≤ M) (x y : Vec d) :
    (interpolationGuard (P.f x) (P.f y)
      (pairing (P.grad y) (x - y))
      ((lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ)) M).Holds := by
  have hbase := euclidean_interpolation_of_smooth_convex P x y
  have hN : 0 ≤ (lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ) := sq_nonneg _
  have hcoef :
      (lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ) / (2 * M) ≤
        (lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ) / (2 * P.L) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hM)
      (mul_pos (by norm_num) P.L_pos)).2
    nlinarith
  rw [interpolationGuard_holds_iff]
  linarith
end O3
