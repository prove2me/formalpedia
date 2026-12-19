-- Prove2me | solution 1 for GlobalTheory.TestClassObj.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T19:25:19.199757+00:00
-- url     : https://prove2.me/submissions/513ab54d-3bd1-47fd-9d2e-1ead73067d89

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_c5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionFlagEigenvalueStatement
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestValOfHhTest
import Definitions.hex_d7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAtOfPrismaticStatement
import Definitions.hex_d8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourthPowerSumAtObjectsStatement
import Definitions.hex_ae.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePowerSumAndSiegelStatement
import Definitions.hex_0c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamAtOfCh2ConstantStatement
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Ch2HodgeVanishesOfPoincareStatement
import Definitions.hex_31.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionEstimateOfDuality
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_CovTest_testVal_of_hhTest
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_cc.hex_82.Thm_GlobalTheory_T_ch2HodgeVanishes_of_poincareDeRhamDuality
import Theorems.hex_31.hex_5e.Thm_GlobalTheory_T_de_rham_at_of_ch2_constant
import Theorems.hex_27.hex_45.Thm_GlobalTheory_T_fourth_power_sum_at_objects
import Theorems.hex_a7.hex_56.Thm_GlobalTheory_T_hodge_tate_power_sum_and_siegel
import Theorems.hex_31.hex_77.Thm_GlobalTheory_T_lattice_at_of_prismatic
import Theorems.hex_38.hex_76.Thm_GlobalTheory_T_test_function_flag_eigenvalue
import Theorems.hex_23.hex_02.Thm_GlobalTheory_T_weights_sum_to_volume_proportional
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTies1_deg
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory GlobalTheory.TestClassObj
namespace GlobalTheory.TestClassObj
theorem _root_.solution : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB → PrismaticDieudonnePerfd →
    PoincareDeRhamDuality → (∃ r, Ch2Const r) → TestSt := by
  intro hX h2 hH hR hSW hPr hPD hC
  obtain ⟨r, hr⟩ := hC
  have hV := GlobalTheory.T.ch2HodgeVanishes_of_poincareDeRhamDuality hX h2 hPD
  refine ⟨r, fun D O hO hf A T H h hh hhh Φ hΦ => ?_⟩
  have hz := GlobalTheory.T.hodge_tate_power_sum_and_siegel h2 hH hR hSW D O hO hf A T H h
  exact GlobalTheory.CovTest.testVal_of_hhTest r D O.Y Φ hh hf hΦ (GlobalTheory.T.weights_sum_to_volume_proportional h2 hH D O hO hf A T H h).2.2
    (by rw [HhTest, GlobalTheory.T.test_function_flag_eigenvalue h2 hH.deg h2.p4 hR D O.Y hh hhh, bcFl]; ring) (GlobalTheory.T.lattice_at_of_prismatic h2 hH hR hSW hPr D O hO hf A T H h)
    (GlobalTheory.T.fourth_power_sum_at_objects hX h2 hH hR hSW hPr D O hO hf A T H h) hz.1 hz.2 (GlobalTheory.T.de_rham_at_of_ch2_constant hSW hX h2 hH hR hV r hr D O hO hf A T H h)
end GlobalTheory.TestClassObj
