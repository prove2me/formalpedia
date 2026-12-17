-- Prove2me | solution 1 for GlobalTheory.SlopeDesc.meanGe_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:01.97111+00:00
-- url     : https://prove2.me/submissions/d2cb2ae4-01bc-4156-8e92-4defa6fe6f7f

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_57.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValuesStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
import Theorems.hex_a0.hex_36.Thm_GlobalTheory_SlopeDesc_le_compVolSlope
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b1.hex_7a.Thm_Formalism_MainNotions_GL3Theta_IsModel_toU
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f5.hex_4c.Thm_GlobalTheory_CovTop_Inhab_norm_neg_cmConstant_eq_at_all_embeddings
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3e.hex_ad.Thm_GlobalTheory_KeyCover_nonempty_keySec_of_family
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_d7.hex_98.Thm_GlobalTheory_LevGeo_Laws_xiAbs
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_4e.hex_1e.Thm_GlobalTheory_ShFam_FinalTheorems_xiAbs
import Theorems.hex_d8.hex_c6.Thm_GlobalTheory_ShFam_FinalTheorems_xi_eq
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_3b.hex_ed.Thm_GlobalTheory_ShFam_UnfFam_xi_eq
import Theorems.hex_da.hex_5e.Thm_GlobalTheory_SlopeDesc_rulBC_idem
import Theorems.hex_d6.hex_a6.Thm_GlobalTheory_T_compactification_change_preserves_algebraic_values
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_25.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatB_xi_eq
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.FieldBC GlobalTheory.FieldBCModel GlobalTheory.FlatLine GlobalTheory.OneMapAll Filter
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.SlopeDesc
open GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.SlopeDesc
theorem _root_.solution : ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o → 2 < Module.finrank ℚ D.host.E / 2 → ∀ (c' : Coeff Y.d.l₂), Y.d.c₂.F ≤ c'.F → ∀ (U' : GlobalTheory.ShFam.UnfFam Y.d.Xo₂ c' D.R.r (-D.host.xi0)) (u : GlobalTheory.AllWt.Weight (T.Q.Dw j)) (B X : ℝ), (∀ τ, StrictAnti (u τ)) → MeanGe (fun σ => GlobalTheory.ThetaDictCompare.toU (U'.U σ)) (xiR D) u B X → MeanGe Y.U (xiR D) u B X := by
  intro D T j Y e o hY _ c' hle U' u B X hu ⟨sl, h1, h2⟩
  have hr : 1 ≤ D.R.r := by
    have := D.R.two_le_m
    unfold Formalism.BasicNotions.Ranks.r
    omega
  have hσ : GoodEmb Y.d.c₂ Y.d.c₂.F.val.toRingHom := rfl
  obtain ⟨hrk, -, -, -, -, g, ee, F, -⟩ := hY.unf _ hσ
  have hpq : 1 ≤ (T.Q.Dw j).p + (T.Q.Dw j).q := hrk ▸ hr
  have hκ := GlobalTheory.KeyCover.nonempty_keySec_of_family _ _ _ _ _ _ _ hσ ee F hpq hY.geo
  have hU : UnifOf Y.U (xiR D) := fun σ h => ⟨hY.unf σ h, hY.xiAbs σ h⟩
  have hU' : UnifOf (fun σ => GlobalTheory.ThetaDictCompare.toU (U'.U σ)) (xiR D) := fun σ h =>
    ⟨(U'.unf hr σ h).1, fun k τ => (congrArg (fun z => ‖τ z‖) (U'.xi_eq σ k)).trans (Inhab.norm_neg_cmConstant_eq_at_all_embeddings τ)⟩
  obtain ⟨eC, hC⟩ := GlobalTheory.T.compactification_change_preserves_algebraic_values _ _ _ _ _ _ c' hle hY.geo
  refine ⟨fun Z => sl (eC Z), fun Z => le_compVolSlope hle hU hU' hκ hpq
    (rulBC_idem hle eC (fun Z => hC Z 0 0) Z) _ B hu (h1 _), ?_⟩
  rwa [finsum_comp_equiv eC, Nat.card_congr eC]
end GlobalTheory.SlopeDesc
