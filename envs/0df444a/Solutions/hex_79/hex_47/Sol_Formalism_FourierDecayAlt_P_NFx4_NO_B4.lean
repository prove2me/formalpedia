-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.B4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:37.229505+00:00
-- url     : https://prove2.me/submissions/e57573c7-1f2f-44de-8e99-6878081f574e

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_50.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_up_ne
import Theorems.hex_b4.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_up_diff
import Theorems.hex_e5.hex_7d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_kap
import Theorems.hex_1e.hex_9d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kappa_commute_raising_constant
import Theorems.hex_31.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_upper_right
import Theorems.hex_2c.hex_1b.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_star_block_zero
import Theorems.hex_6d.hex_bd.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_mid_zero
import Theorems.hex_aa.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_GxB_comm
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_a4.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_raising_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) {ρ ρ' : M.Ty P} (hU : M.Up P l ρ ρ') (Y : ℂ) :
    Pj d ρ * d.QQ Y 0 1 * Pj d ρ' = M.xEx P {l} ρ Y • (Pj d ρ * star (d.SS l) * Pj d ρ') := by
  classical
  rw [normal_form_upper_right, mul_add, add_mul, mid_zero (NO.up_ne hl hU).symm (GxB_comm hRel Y (fun f => kappa_commute_raising_constant hRel f Y)), zero_add]
  unfold Q.NFData.S12
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single l]
  · rw [← mul_assoc (Pj d ρ), Pj_kap, smul_mul_assoc, smul_mul_assoc]
  · intro j _ hjl
    have : ¬ M.Up P j ρ ρ' := fun h => hjl (NO.up_diff hl hU h)
    rw [← mul_assoc (Pj d ρ), Pj_kap, smul_mul_assoc, smul_mul_assoc, star_block_zero hRel this, smul_zero]
  · intro h; exact absurd hl h
end Formalism.FourierDecayAlt.P.NFx4.NO
