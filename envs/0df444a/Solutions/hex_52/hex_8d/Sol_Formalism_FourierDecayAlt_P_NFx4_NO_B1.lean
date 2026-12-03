-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.B1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:32.936164+00:00
-- url     : https://prove2.me/submissions/3f4330ce-c2cd-4e3c-93c4-fef21ec1d8ae

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_50.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_up_ne
import Theorems.hex_b4.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_up_diff
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_1a.hex_7c.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kappa_commute_l0
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_1a.hex_aa.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_block_zero
import Theorems.hex_6d.hex_bd.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_mid_zero
import Theorems.hex_aa.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_GxB_comm
import Theorems.hex_45.hex_77.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_l0
import Theorems.hex_4a.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_l0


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
    Pj d ρ' * d.QQ Y 1 0 * Pj d ρ = M.xEx P {l} ρ Y • (Pj d ρ' * d.SS l * Pj d ρ) := by
  classical
  rw [normal_form_lower_left, mul_add, add_mul, mid_zero (NO.up_ne hl hU) (GxB_comm hRel Y (fun f => kappa_commute_l0 hRel f Y)), zero_add]
  unfold Q.NFData.weightedSumBis
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single l]
  · rw [mul_assoc (Pj d ρ'), mul_assoc (d.SS l), kap_Pj, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  · intro j _ hjl
    have : ¬ M.Up P j ρ ρ' := fun h => hjl (NO.up_diff hl hU h)
    rw [mul_assoc (Pj d ρ'), mul_assoc (d.SS j), kap_Pj, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      block_zero hRel this, smul_zero]
  · intro h; exact absurd hl h
end Formalism.FourierDecayAlt.P.NFx4.NO
