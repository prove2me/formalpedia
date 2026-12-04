-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.uw_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:24.146435+00:00
-- url     : https://prove2.me/submissions/dac2d76a-c060-426a-981a-7c9b8a8380e0

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_ae.hex_37.Thm_Formalism_FourierDecayAlt_P_PBM_herm_lift_gen
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_PBM_liftVec_inj
import Theorems.hex_ca.hex_fd.Thm_Formalism_FourierDecayAlt_P_PBM_uw_block
import Theorems.hex_e1.hex_f9.Thm_Formalism_FourierDecayAlt_P_B2x4_mem_UH_of_herm
import Theorems.hex_40.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_UH
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_b6.hex_03.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_mem_UH_of_herm
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (o ρ : ℕ) (z : Fin (2 * ρ + k + 1) → ℂ) (G : B.Mat k (o + ρ))
    (hG : G ∈ UWset k (o + ρ) (liftVec k o ρ z)) : midB o ρ G ∈ UWset k ρ z := by
  have hb := uw_block o ρ z G hG
  have hlift : ∀ v, liftVec k o ρ (midB o ρ G *ᵥ v) = G *ᵥ liftVec k o ρ v := by
    intro v; rw [← lev_mulVec_lift, hb]
  refine ⟨TwoByOneBlock.mem_UH_of_herm fun x x' => ?_, fun a => ⟨?_, ?_⟩, ?_⟩
  · rw [← herm_lift_gen o ρ, hlift, hlift, TwoByOneBlock.herm_UH hG.1, herm_lift_gen]
  · apply liftVec_inj o ρ
    rw [hlift, ← bvec_levPos]
    have e : levPos k o ρ (eI k ρ a) = eI k (o + ρ) ⟨a.val + o, by omega⟩ := by ext; simp [levPos, eI]
    rw [e]; exact (hG.2.1 _).1
  · apply liftVec_inj o ρ
    rw [hlift, ← bvec_levPos]
    have e : levPos k o ρ (esI k ρ a) = esI k (o + ρ) ⟨a.val + o, by omega⟩ := by
      have := a.isLt; ext; simp [levPos, esI]; omega
    rw [e]; exact (hG.2.1 _).2
  · apply liftVec_inj o ρ
    rw [hlift]; exact hG.2.2
end Formalism.FourierDecayAlt.P.PBM
