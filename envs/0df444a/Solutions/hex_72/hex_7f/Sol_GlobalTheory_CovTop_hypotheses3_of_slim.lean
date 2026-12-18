-- Prove2me | solution 1 for GlobalTheory.CovTop.hypotheses3_of_slim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:40.566672+00:00
-- url     : https://prove2.me/submissions/66f384d3-1067-488a-a2dc-921b70eb5313

import Mathlib
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_ed.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefProd
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_d7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylModuleSimpleClosedLowestAlcove
import Definitions.hex_8c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrStOfHasseNormSt
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_62.hex_65.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrincipalPolarisationUniqueSection
import Definitions.hex_ca.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicField
import Definitions.hex_0e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartsOfSiegelOfForFan
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusOfFormMixedProjection
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionFormulaAndChernDegreeOfHeightProjectio
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefNumericsOfRiemannRoch
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamOfDualityStatement
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckDeformationOfLifting
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
import Definitions.hex_2b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaSpecialUnitaryOfSuStatement
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hypotheses3OfSlim
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_f2.hex_1a.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_approx
import Theorems.hex_c7.hex_8c.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f3.hex_96.Thm_GlobalTheory_AbLaw_principalPolarisation_unique_section
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_3e.hex_90.Thm_GlobalTheory_Alc_inducedSimpleLowestAlcove
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_fb.hex_9e.Thm_GlobalTheory_ClassSumCompare_approx
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_3d.hex_0d.Thm_GlobalTheory_LocalQuad_landherrSt_of_hasseNormSt
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_92.hex_39.Thm_GlobalTheory_Published_ArithHilbertSamuel_volNef
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_76.hex_0b.Thm_GlobalTheory_Published_DeRhamCanonicalExtension_toroidalCompactification
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_Published_GrothendieckDeformation_grothendieckMessing
import Theorems.hex_e0.hex_a9.Thm_GlobalTheory_Published_arCalc_of_form_mix_projection
import Theorems.hex_a7.hex_86.Thm_GlobalTheory_Published_arDegree_of_heightProjection
import Theorems.hex_04.hex_04.Thm_GlobalTheory_Published_chowFormExists_holds
import Theorems.hex_77.hex_05.Thm_GlobalTheory_Published_cycleHeights_of_arCalc
import Theorems.hex_1b.hex_b5.Thm_GlobalTheory_Published_grothendieckDeformation_of_lifting
import Theorems.hex_f7.hex_05.Thm_GlobalTheory_Published_nefNumerics_of_product_of_riemannRoch
import Theorems.hex_e8.hex_ed.Thm_GlobalTheory_Published_serreHolomorphicSections_holds
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_Published_toroidalCharts_of_siegel_of_forFan
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt
import Theorems.hex_6b.hex_f7.Thm_GlobalTheory_SS_semistableReductionSt
import Theorems.hex_12.hex_e8.Thm_GlobalTheory_SatForm_scholzeWeinsteinB_of_subspaces
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_bd.hex_42.Thm_GlobalTheory_T_abelian_de_rham_of_duality
import Theorems.hex_c4.hex_cd.Thm_GlobalTheory_T_tamagawa_special_unitary_of_su
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_95.hex_55.Thm_GlobalTheory_abMulN_holds
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CovTop
namespace GlobalTheory.CovTop
theorem _root_.solution : Slim → GlobalTheory.Published.CubeTheorem →
    GlobalTheory.Published.ScholzeWeinsteinB ∧ Hypotheses3 ∧ GlobalTheory.CovHt.HypothesesH := by
  intro h hcube
  have p4 : GlobalTheory.Published.ArCalc := GlobalTheory.Published.arCalc_of_form_mix_projection h.arForm h.arMix h.htProj
  have p5 : GlobalTheory.Published.AbelianDeRham := GlobalTheory.T.abelian_de_rham_of_duality hcube h.dr h.crys h.dual h.poinc
  have g1 : GlobalTheory.Published.GrothendieckDeformation := GlobalTheory.Published.grothendieckDeformation_of_lifting p5 h.lift
  have hs : GlobalTheory.Published.HasseNormSt := GlobalTheory.QNorm.hasseNormSt
  refine ⟨GlobalTheory.SatForm.scholzeWeinsteinB_of_subspaces h.prism h.pdiv, ?_, ?_⟩
  · refine ⟨?_, g1, h.chowCut⟩
    exact
      { p1 := h.canExt.toroidalCompactification
        p2 := h.volGe
        p3 := h.hs.volNef
        p4 := p4
        p5 := p5
        p6 := GlobalTheory.T.tamagawa_special_unitary_of_su h.tam
        p8 := h.ray
        p12 := GlobalTheory.SS.semistableReductionSt
        p13 := h.approx
        p14 := h.green
        p16 := ⟨h.good, h.push⟩
        p19 := GlobalTheory.LocalQuad.landherrSt_of_hasseNormSt hs
        p20 := hs
        p22 := h.homExt
        p23 := GlobalTheory.Alc.inducedSimpleLowestAlcove
        p25 := GlobalTheory.AbLaw.principalPolarisation_unique_section
        p26 := GlobalTheory.abMulN_holds
        q1 := g1.grothendieckMessing
        q3 := h.canExt
        q4 := h.prism
        q6 := h.kv
        q7 := GlobalTheory.Published.nefNumerics_of_product_of_riemannRoch h.nefProd h.nefRR
        q8 := h.l2
        q9 := h.hs
        q10 := GlobalTheory.Published.chowFormExists_holds
        q11 := GlobalTheory.Published.cycleHeights_of_arCalc p4
        q13 := GlobalTheory.Published.serreHolomorphicSections_holds
        q15 := ⟨h.nadel, h.nonKlt⟩
        q16 := h.princ
        q18 := h.alg }
  · exact ⟨h.sieg, h.fan, GlobalTheory.Published.toroidalCharts_of_siegel_of_forFan h.sieg h.fan,
      GlobalTheory.Published.arDegree_of_heightProjection h.htProj h.chern⟩
end GlobalTheory.CovTop
