-- Prove2me | solution 1 for GlobalTheory.Fc.S0.ontoX_and_lamLow_of_classicalTheoremsUE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:52:08.555088+00:00
-- url     : https://prove2.me/submissions/9192e542-52f6-4ed7-8e17-0822f692460e

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamLowOfPublished
import Definitions.hex_2a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PublishedInputsImplyGalois
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsOfHyp
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions
import Definitions.hex_a2.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OntoXAndLamLowOfPublishedUE
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_be.hex_bc.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_geo
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_52.hex_22.Thm_GlobalTheory_BigOn_ontoX_of_classicalTheorems
import Theorems.hex_d3.hex_de.Thm_GlobalTheory_BigTop_lamLow_of_classicalTheorems
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_dd.hex_b4.Thm_GlobalTheory_LocLanglandsBridge_localLanglandsGL_of_depthZero_zelevinsky_bernstein
import Theorems.hex_e2.hex_b8.Thm_GlobalTheory_Mem_LiteralAutomorphy_JoinOut_intro
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_89.hex_85.Thm_GlobalTheory_Published_GlobalArtinReciprocity_heckeLAdicCharacter
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.S0
namespace GlobalTheory.Fc.S0
theorem _root_.solution :
    S0.HypothesesUE → GlobalTheory.BigOn.OntoX ∧ GlobalTheory.BigTop.LamLow := by
  intro P
  exact ⟨GlobalTheory.BigOn.ontoX_of_classicalTheorems P.greenCuspidal P.clozelCohomological P.cohomologicalCsdTempered
      P.heckeLAdicCharacter P.chebotarevDegreeOne P.discreteSpectrumGL
      P.galoisRepOfPolarizedCuspidal P.baseChangeDefiniteUnitary
      P.bhattScholzeCrystallineLattices P.heckeLAdicCharacterAbove P.cuspRapidDecay
      (GlobalTheory.LocLanglandsBridge.localLanglandsGL_of_depthZero_zelevinsky_bernstein P.litN.loc.llc P.litN.loc.conv P.litN.loc.dzc
      P.litN.loc.dzi P.litN.loc.brauer P.litN.loc.chev P.globalArtinReciprocity P.litN.loc.exh
      P.litN.loc.multi P.litN.loc.cos P.litN.loc.zel P.litN.loc.geo P.litN.loc.bz)
      P.discreteSeriesCover P.casselmanWallach,
    GlobalTheory.BigTop.lamLow_of_classicalTheorems P.cuspRapidDecay P.weilSiegelFormulaUnitary
      P.siegelWeilUnitaryConvergent P.doublingMethod P.unramifiedDoublingGL
      P.bernsteinZelevinskyFiniteness P.formalDegreeCompactDual⟩
end GlobalTheory.Fc.S0
