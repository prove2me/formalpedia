-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:44:41.302576+00:00
-- url     : https://prove2.me/submissions/d4aea3b6-97f1-41cf-9973-9f619991a439

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BudgetOfSizeAndWeight
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBoundOfHeightPrintsStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHeightBoundOfLatticeBoundStatement
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_01.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionExtendsComponentStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSectionsStatement
import Definitions.hex_be.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSqStatement
import Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrimeStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursiveStatement
import Definitions.hex_fb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVolumeLeCountStatement
import Definitions.hex_09.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidalStatement
import Definitions.hex_d3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBoundStatement
import Definitions.hex_06.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbarStatement
import Definitions.hex_5a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSemipositiveNefSmallRStatement
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSemipositiveFibrewiseStatement
import Definitions.hex_01.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersectionStatement
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersectionStatement
import Definitions.hex_85.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBoundStatement
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SourceStatementOfSlope
import Theorems.hex_18.hex_cd.Thm_Formalism_CountingSumsFrames_vdm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_cf.hex_10.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_sum_comp
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_d7.hex_8b.Thm_GlobalTheory_CM_CurveFamily_prod_comp
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_ChartCmp_JEq_refl
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_CompHt_map_vdm
import Theorems.hex_1f.hex_7e.Thm_GlobalTheory_CompHt_weylProd_eq
import Theorems.hex_44.hex_0e.Thm_GlobalTheory_CurveRootGeometry_DegRel_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_a7.hex_21.Thm_GlobalTheory_FinitePartTower_Agree_symm
import Theorems.hex_54.hex_f0.Thm_GlobalTheory_FlagLocal_Same_refl
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_ff.hex_93.Thm_GlobalTheory_FrameBaseChange_prod_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_9c.hex_3a.Thm_GlobalTheory_GeoGraft_Keeps_refl
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_a1.hex_da.Thm_GlobalTheory_GradedCompare_Cmp_symm
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_b0.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticBasisLevel_SamePoint_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_4f.hex_96.Thm_GlobalTheory_LamF_Ind_prod_comp
import Theorems.hex_ea.hex_5d.Thm_GlobalTheory_LocM_SameFlag_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_3f.hex_49.Thm_GlobalTheory_MatrixPower_prod_comp
import Theorems.hex_16.hex_cd.Thm_GlobalTheory_OneBasis_ShortSum_sum_comp
import Theorems.hex_84.hex_07.Thm_GlobalTheory_OneBasis_UnifLoc_sum_comp
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_f2.hex_21.Thm_GlobalTheory_PowMatrixLinear_prod_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_57.hex_7a.Thm_GlobalTheory_ThetaDictCompare_SameVal_refl
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a6.hex_ab.Thm_GlobalTheory_UT_MixedConv_prod_comp
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution {ι ι' : Type} [Fintype ι] [Fintype ι'] (ψ : ι ≃ ι') {n n' : ℕ} (h : n' = n) (u : ι' → Fin n' → ℤ) :
    (∑ t, ∑ i, |(u (ψ t) (Fin.cast h.symm i) : ℝ)| = ∑ τ, ∑ i, |(u τ i : ℝ)|) ∧
    (⨆ x : ι × Fin n, |(u (ψ x.1) (Fin.cast h.symm x.2) : ℝ)|) = (⨆ x : ι' × Fin n', |(u x.1 x.2 : ℝ)|) ∧
    (∑ t, ((⨆ i, (u (ψ t) (Fin.cast h.symm i) : ℝ)) - ⨅ i, (u (ψ t) (Fin.cast h.symm i) : ℝ)) =
      ∑ τ, ((⨆ i, (u τ i : ℝ)) - ⨅ i, (u τ i : ℝ))) ∧
    Formalism.DegreeFormula.weylProd (fun t i => (u (ψ t) (Fin.cast h.symm i) : ℝ)) = ((vdm u : ℤ) : ℝ) / (vdm (stdWt ι' n') : ℤ) := by
  subst h
  refine ⟨ψ.sum_comp fun τ => ∑ i, |(u τ i : ℝ)|, (ψ.prodCongr (Equiv.refl _)).iSup_comp (g := fun x => |(u x.1 x.2 : ℝ)|),
    ψ.sum_comp fun τ => (⨆ i, (u τ i : ℝ)) - ⨅ i, (u τ i : ℝ), ?_⟩
  rw [show ((vdm u : ℤ) : ℝ) = _ from map_vdm (Int.castRingHom ℝ) u, ← weylProd_eq]
  exact ψ.prod_comp fun τ => ∏ i, ∏ k, if i < k then ((u τ i : ℝ) - u τ k) / ((k : ℝ) - (i : ℝ)) else 1
end GlobalTheory.CovHt.Link
