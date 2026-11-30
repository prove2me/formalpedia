-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GaussDetFactor_proof_04dbed974b95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T05:54:39.765714+00:00
-- url     : https://prove2.me/submissions/f45ad7d3-80d1-43f4-963e-b3b76058ee4e

import Mathlib
import Definitions.hex_ff.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGauss
import Definitions.hex_09.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGaussDetFactor
import Theorems.hex_b5.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_PGaussDetFactor_rpow_neg_half_sq_9e88fb0bb258

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open PGaussDetFactor
namespace GroundTheory.Heights₂.Heights
namespace GaussDetFactor
theorem _root_.solution : GaussDetFactor.Statement := by
  intro g Y B hY hBY
  have hd : 0 < Y.det := hY.det_pos
  have hsq : B.det ^ 2 = (1 / 2 : ℝ) ^ g * Y.det := by
    have := congrArg Matrix.det hBY
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at this
    rw [sq]; exact this
  have hB0 : 0 < |B.det| := by
    have : B.det ^ 2 ≠ 0 := by rw [hsq]; positivity
    exact abs_pos.mpr (fun h => this (by rw [h]; ring))
  have hL : 0 ≤ |B.det|⁻¹ := (inv_pos.mpr hB0).le
  have hR : 0 ≤ √2 ^ g * Y.det ^ (-(1 / 2 : ℝ)) := by positivity
  refine (pow_left_inj₀ hL hR (two_ne_zero)).mp ?_
  rw [inv_pow, sq_abs, hsq, mul_pow, rpow_neg_half_sq hd, ← pow_mul, mul_comm g 2, pow_mul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_inv, one_div, inv_pow, inv_inv]
end GaussDetFactor
end GroundTheory.Heights₂.Heights
