-- Prove2me | solution 1 for GlobalTheory.InterpMetricObj.size_inR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:39:48.890623+00:00
-- url     : https://prove2.me/submissions/95e69253-8600-4d93-adc6-751077a6f1ae

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_62.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundaryStatement
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowthStatement
import Definitions.hex_20.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmoothStatement
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFarStatement
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialApproximationStatement
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBound
import Theorems.hex_e9.hex_f0.Thm_GlobalTheory_InterpMetricObj_ph_linear
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_06.hex_d0.Thm_GlobalTheory_T_plurisubharmonic_off_boundary
import Theorems.hex_1d.hex_6c.Thm_GlobalTheory_T_potential_log_growth_bound
import Theorems.hex_4d.hex_aa.Thm_GlobalTheory_T_potential_smooth_off_boundary
import Theorems.hex_3f.hex_5b.Thm_GlobalTheory_T_truncated_plurisubharmonic_correction
import Theorems.hex_1a.hex_03.Thm_GlobalTheory_T_truncated_potential_approximation
import Theorems.hex_92.hex_d5.Thm_GlobalTheory_T_truncated_potential_log_growth
import Theorems.hex_cb.hex_8a.Thm_GlobalTheory_T_truncated_potential_smooth
import Theorems.hex_f0.hex_6a.Thm_GlobalTheory_T_truncated_potential_vanishes_far
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.InterpMetricObj
namespace GlobalTheory.InterpMetricObj
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, (T.F c).Size ∧ (T.F c).InR O.Y.j := by
  intro h1 h2 D O hC hf A T H h c
  have hlog : ∀ σ x, x ∉ (T.M c).Z σ → 0 ≤ Real.log ((T.M c).r σ x) := fun σ x hx =>
    Real.log_nonneg (by linarith [Real.add_one_le_exp 1, ((T.M c).bd σ).2.2.2.2.2.1 x hx])
  obtain ⟨C₁, hC₁⟩ := GlobalTheory.T.potential_log_growth_bound h1 h2 D O hC hf A T H h c
  obtain ⟨C₂, hC₂⟩ := GlobalTheory.T.truncated_potential_log_growth h1 h2 D O hC hf A T H h c
  obtain ⟨C₃, hC₃⟩ := GlobalTheory.T.truncated_potential_approximation h1 h2 D O hC hf A T H h c
  refine ⟨⟨ph_linear D O hC hf A T H h c, GlobalTheory.T.potential_smooth_off_boundary h1 h2 D O hC hf A T H h c, GlobalTheory.T.plurisubharmonic_off_boundary h1 h2 D O hC hf A T H h c,
    max C₁ C₂, fun u σ x hx => ⟨?_, fun R hR => ?_⟩⟩, fun σ => ?_⟩
  · refine (hC₁ u σ x hx).trans (mul_le_mul_of_nonneg_right ?_ (hlog σ x hx))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · refine (hC₂ u σ x hx R hR).trans (mul_le_mul_of_nonneg_right ?_ (hlog σ x hx))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · obtain ⟨b, p, hP, C₄, hC₄⟩ := GlobalTheory.T.truncated_plurisubharmonic_correction h1 h2 D O hC hf A T H h c σ
    refine ⟨b, p, hP, max C₃ C₄, fun u R hR => ⟨GlobalTheory.T.truncated_potential_smooth h1 h2 D O hC hf A T H h c u σ R hR,
      fun hu => hC₄ _ (le_max_right _ _) u R hR hu, fun x hx => ⟨GlobalTheory.T.truncated_potential_vanishes_far h1 h2 D O hC hf A T H h c u σ R hR x hx,
      fun hr => (hC₃ u σ R hR x hx hr).trans ?_⟩⟩⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (by linarith)
end GlobalTheory.InterpMetricObj
