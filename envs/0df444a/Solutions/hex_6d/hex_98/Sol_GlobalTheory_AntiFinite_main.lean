-- Prove2me | solution 1 for GlobalTheory.AntiFinite.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T14:42:58.863862+00:00
-- url     : https://prove2.me/submissions/3a78db88-689b-4609-92f0-6244c7d6edcc

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_32.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogSwapSymmetricStatement
import Definitions.hex_57.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlagStatement
import Definitions.hex_3f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapFlagDegreeIdentityStatement
import Definitions.hex_01.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleStatementOfPrismaticStatement
import Definitions.hex_4d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapFlagArithDegreeChernStatement
import Definitions.hex_f1.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowLinAddCompEqZero
import Definitions.hex_5d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetryFromPrismaticDieudonne
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_09.hex_9a.Thm_GlobalTheory_CovTest_antisym_of_swapEq
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_19.hex_cf.Thm_GlobalTheory_T_bundle_statement_of_prismatic
import Theorems.hex_f4.hex_3e.Thm_GlobalTheory_T_exists_homog_swap_symmetric
import Theorems.hex_50.hex_e4.Thm_GlobalTheory_T_swap_flag_arith_degree_chern
import Theorems.hex_70.hex_7d.Thm_GlobalTheory_T_swap_flag_degree_identity
import Theorems.hex_13.hex_c1.Thm_GlobalTheory_T_swap_symmetric_implies_swap_flag
import Theorems.hex_23.hex_02.Thm_GlobalTheory_T_weights_sum_to_volume_proportional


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
open GlobalTheory GlobalTheory.AntiFinite
namespace GlobalTheory.AntiFinite
theorem _root_.solution : Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB → PrismaticDieudonnePerfd → AntiSt := by
  intro hP2 hPH hRA hSW hPD
  have hAr : ArCalc := hP2.p4
  obtain ⟨G, hG, hG2⟩ := GlobalTheory.T.exists_homog_swap_symmetric hAr hRA
  have hFl : SwapFl G := GlobalTheory.T.swap_symmetric_implies_swap_flag hAr G hG hG2
  have hBun : BunSt := by apply GlobalTheory.T.bundle_statement_of_prismatic <;> assumption
  have hX := GlobalTheory.T.swap_flag_arith_degree_chern hP2 hPH hRA hBun G hG hFl
  have hMu := GlobalTheory.T.weights_sum_to_volume_proportional hP2 hPH
  intro D O hCore hf A T H hR hh hIs Φ hΦ
  exact GlobalTheory.CovTest.antisym_of_swapEq D O.Y Φ hh G hΦ (hMu D O hCore hf A T H hR).2.2
    (GlobalTheory.T.swap_flag_degree_identity hP2 hPH.deg G hG hFl D O.Y hh hIs) (hX D O hCore hf A T H hR)
end GlobalTheory.AntiFinite
