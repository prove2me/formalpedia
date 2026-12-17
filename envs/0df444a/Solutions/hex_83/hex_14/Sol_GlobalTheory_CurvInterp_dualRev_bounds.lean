-- Prove2me | solution 1 for GlobalTheory.CurvInterp.dualRev_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:41:09.756058+00:00
-- url     : https://prove2.me/submissions/9b754f8e-a848-4ad6-87df-4dfb5628fd6b

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_50.hex_15.Thm_GlobalTheory_CurvInterp_form_dualGram_le
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_CurvInterp_form_submatrix_equiv
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_CurvInterp_posDef_dualRev
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_CurvInterp_dualRev_one
import Theorems.hex_44.hex_8c.Thm_GlobalTheory_CurvInterp_opNorm_dualRev_le
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_CurvInterp_isPosFrame_dualRev
import Theorems.hex_66.hex_11.Thm_GlobalTheory_CurvInterp_conn_dualRev
import Theorems.hex_b6.hex_c2.Thm_GlobalTheory_CurvInterp_curv_dualRev
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_82.hex_83.Thm_GlobalTheory_HTLat_OmegaRank_Corr_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_HermFrame_IsHermFrame_two
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_83.hex_8f.Thm_GlobalTheory_ThetaCompare_Reg_two
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {q : ℕ}
namespace GlobalTheory.CurvInterp
theorem _root_.solution : ∀ (e q : ℕ) (U : Set (Fin e → ℂ)) (H : (Fin e → ℂ) → Matrix (Fin q) (Fin q) ℂ),
    GlobalTheory.HermFrame.IsPosFrame U H → GlobalTheory.HermFrame.IsPosFrame U (fun z => dualRev (H z)) ∧
    (∀ (G : (Fin e → ℂ) → Matrix (Fin e) (Fin e) ℂ) (C : ℝ),
      GlobalTheory.HermFrame.OneFormBound U (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ)) G (GlobalTheory.HermFrame.conn H) C →
      GlobalTheory.HermFrame.OneFormBound U (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ)) G
        (GlobalTheory.HermFrame.conn fun z => dualRev (H z)) C) ∧
    (∀ (G : (Fin e → ℂ) → Matrix (Fin e) (Fin e) ℂ) (C : ℝ),
      GlobalTheory.HermFrame.TwoFormBound U H G (GlobalTheory.HermFrame.curv H) C →
      GlobalTheory.HermFrame.TwoFormBound U (fun z => dualRev (H z)) G
        (GlobalTheory.HermFrame.curv fun z => dualRev (H z)) C) ∧
    ∀ (H₀ : (Fin e → ℂ) → Matrix (Fin q) (Fin q) ℂ) (r : (Fin e → ℂ) → ℝ) (C : ℝ),
      (∀ z ∈ U, (H₀ z).PosDef) → (∀ z ∈ U, 0 < r z) →
      GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.PowComparable U r C H₀ H →
      GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.PowComparable U r C (fun z => dualRev (H₀ z)) (fun z => dualRev (H z)) := by
  intro e q U H hH
  have hF := hH.isHermFrame
  refine ⟨isPosFrame_dualRev hH, fun G C h z hz => ?_, fun G C h z hz => ?_, fun H₀ r C h0 hr hc z hz v => ?_⟩
  · obtain ⟨-, h2, h3⟩ := h z hz
    refine ⟨PosDef.one, h2, fun ξ => ?_⟩
    rw [conn_dualRev (hF.one hz) (hF.isUnit z hz)]
    have := opNorm_dualRev_le (PosDef.one (n := Fin q) (R := ℂ)) (conn H z ξ)
    rw [dualRev_one] at this
    exact this.trans (h3 ξ)
  · obtain ⟨h1, h2, h3⟩ := h z hz
    refine ⟨posDef_dualRev h1, h2, fun ξ η => ?_⟩
    rw [curv_dualRev (hF.two hz) (hF.isUnit z hz)]
    exact (opNorm_dualRev_le h1 _).trans (h3 ξ η)
  · have hp := hr z hz
    have hb : 0 < r z ^ C := Real.rpow_pos_of_pos hp C
    have hneg : r z ^ (-C) = (r z ^ C)⁻¹ := Real.rpow_neg hp.le C
    have hM := hH.posDef z hz
    have hM₀ := h0 z hz
    have hs : ∀ (M : Matrix (Fin q) (Fin q) ℂ) (v : Fin q → ℂ), form (dualRev M) v v =
        form (dualGram M) (v ∘ Fin.revPerm.symm) (v ∘ Fin.revPerm.symm) :=
      fun M v => form_submatrix_equiv (dualGram M) Fin.revPerm v v
    show r z ^ (-C) * (form (dualRev (H₀ z)) v v).re ≤ (form (dualRev (H z)) v v).re ∧
      (form (dualRev (H z)) v v).re ≤ r z ^ C * (form (dualRev (H₀ z)) v v).re
    rw [hs, hs]
    set u := v ∘ Fin.revPerm.symm
    constructor
    · have := form_dualGram_le hM₀ hM hb.le (fun y => (hc z hz y).2) u
      rw [hneg]
      calc (r z ^ C)⁻¹ * (form (dualGram (H₀ z)) u u).re
          ≤ (r z ^ C)⁻¹ * (r z ^ C * (form (dualGram (H z)) u u).re) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 hb.le)
        _ = _ := by field_simp
    · refine form_dualGram_le hM hM₀ hb.le (fun y => ?_) u
      have h1 := (hc z hz y).1
      rw [hneg] at h1
      calc (form (H₀ z) y y).re = r z ^ C * ((r z ^ C)⁻¹ * (form (H₀ z) y y).re) := by
            field_simp
        _ ≤ r z ^ C * (form (H z) y y).re := mul_le_mul_of_nonneg_left h1 hb.le
end GlobalTheory.CurvInterp
