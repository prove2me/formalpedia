-- Prove2me | solution 1 for O3.ogmgThetaZero_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:13.349816+00:00
-- url     : https://prove2.me/submissions/22e99eec-1dad-4f18-aeff-87306afc9108

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Theorems.hex_89.hex_d8.Thm_O3_ogmgThetaTail_pos
import Theorems.hex_ba.hex_bc.Thm_O3_ogmgThetaTail_ge
import Theorems.hex_5d.hex_d7.Thm_O3_thetaZeroStep_ge_sqrtTwo_mul

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℝ) / Real.sqrt 2 ≤ ogmgThetaZero n := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have htail := ogmgThetaTail_ge (n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    norm_num
  have htail' : (n + 1 : ℝ) / 2 ≤ ogmgThetaTail (n - 1) := by
    rw [hcast] at htail
    linarith
  have hzero := thetaZeroStep_ge_sqrtTwo_mul (le_of_lt (ogmgThetaTail_pos (n - 1)))
  rw [ogmgThetaZero]
  calc
    (n + 1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 * ((n + 1 : ℝ) / 2) := by
      field_simp [ne_of_gt hs2pos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ Real.sqrt 2 * ogmgThetaTail (n - 1) :=
      mul_le_mul_of_nonneg_left htail' (Real.sqrt_nonneg _)
    _ ≤ thetaZeroStep (ogmgThetaTail (n - 1)) := hzero
end O3
