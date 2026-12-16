-- Prove2me | solution 1 for GlobalTheory.CovGmin.PrismSpan.polynomialCoefficientEmbeddingNorm_le_of_l1Bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:27:33.80454+00:00
-- url     : https://prove2.me/submissions/4de96b21-63e7-4290-842a-62dbf1232953

import Mathlib
import Definitions.hex_a1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThFamMono
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeries
import Definitions.hex_5c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesDominantWeightIsCuspForm
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_71.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelArithmeticGroupsContainCongruence
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodular
import Definitions.hex_76.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaRuleLinearInHarmonicPolynomial
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCoefficientEmbeddingNormLeOfL1Bound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovGmin GlobalTheory.CovGmin.PrismSpan
namespace GlobalTheory.CovGmin.PrismSpan
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    (c : Coeff l) {n : ℕ} (Q : MvPolynomial (LtN Dw n) c.F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ s : c.F →+* ℂ, ∑ m ∈ Q.support, ‖s (Q.coeff m)‖ ≤ B) :
    GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData.polyNorm c Q ≤ Real.sqrt (Module.finrank ℚ c.F) * B := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData.polyNorm
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hs : ∀ s : c.F →+* ℂ, ∑ m ∈ Q.support, ‖s (Q.coeff m)‖ ^ 2 ≤ B ^ 2 := by
    intro s
    set S := ∑ m ∈ Q.support, ‖s (Q.coeff m)‖ with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ∑ m ∈ Q.support, ‖s (Q.coeff m)‖ ^ 2 ≤ ∑ m ∈ Q.support, ‖s (Q.coeff m)‖ * S := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun m => ‖s (Q.coeff m)‖) (fun _ _ => norm_nonneg _) hm) (norm_nonneg _)
      _ = S * S := by rw [← Finset.sum_mul]
      _ ≤ B * B := mul_le_mul (h s) (h s) hS0 hB
      _ = B ^ 2 := (sq B).symm
  calc ∑ s : c.F →+* ℂ, ∑ m ∈ Q.support, ‖s (Q.coeff m)‖ ^ 2 ≤ ∑ _s : c.F →+* ℂ, B ^ 2 := Finset.sum_le_sum fun s _ => hs s
    _ = (Module.finrank ℚ c.F : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card c.F ℂ, nsmul_eq_mul]
end GlobalTheory.CovGmin.PrismSpan
