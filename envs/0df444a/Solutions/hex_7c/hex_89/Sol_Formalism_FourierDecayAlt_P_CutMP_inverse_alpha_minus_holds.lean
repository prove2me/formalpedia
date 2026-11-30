-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_minus_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:14.26366+00:00
-- url     : https://prove2.me/submissions/9ad593f4-0268-47f3-8f0d-694f3770e179

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_6c.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_sum
import Theorems.hex_86.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_Mr_mul
import Theorems.hex_5c.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_bvec_vecMul
import Theorems.hex_17.hex_e3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_inv_mul_self__c67bd83bcd03
import Theorems.hex_45.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_inv_mul
import Theorems.hex_f0.hex_88.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_alJ_eq
import Theorems.hex_f5.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_besselModelTransportMatrix_mul_right
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open RInvCB
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : RInvAlphaM := by
  intro k r z g S _ hS c
  have hS' : S ∈ UH (Hpk k r) := hS
  have e1 : Mr k r (A0 k r z (g * S)) (fun l => bvec (c l)) =
      Mr k r (A0 k r z g) (fun l => ∑ j, (S⁻¹) (c l) j • bvec j) * S := by
    rw [Mr_mul, besselModelTransportMatrix_mul_right]
    congr 1
    funext l
    rw [← bvec_vecMul, Matrix.vecMul_vecMul, inv_mul_self' hS', Matrix.vecMul_one]
  rw [alJ_eq, e1, Matrix.det_mul, det_Mr_sum]
  have e2 : ∀ J ∈ jSetR k r, alJ k r z g J * ((S⁻¹).submatrix c J).det =
      (Matrix.of fun l l' => (S⁻¹) (c l) (J l')).det * (Mr k r (A0 k r z g) (fun l => bvec (J l))).det := by
    intro J _
    rw [alJ_eq, mul_comm]
    rfl
  rw [Finset.sum_congr rfl e2]
  have key : ∀ X : ℂ, X = (S⁻¹).det * (X * S.det) := fun X => by
    rw [mul_comm X, ← mul_assoc, det_inv_mul hS', one_mul]
  exact key _
end Formalism.FourierDecayAlt.P.CutMP
