-- Prove2me | solution 1 for GlobalTheory.T.exists_homogeneous_swap_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:24:29.001267+00:00
-- url     : https://prove2.me/submissions/a992bf4c-23de-417b-8b54-629912a1dad3

import Mathlib
import Definitions.hex_88.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegular
import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_9b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegularStatement
import Theorems.hex_b4.hex_04.Thm_GlobalTheory_CovTest_SwapLine_swapReg_exists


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ArCalc → ∃ G, Homog G ∧ SwapReg G := by
  first | exact @GlobalTheory.CovTest.SwapLine.swapReg_exists | exact GlobalTheory.CovTest.SwapLine.swapReg_exists | (intros; apply GlobalTheory.CovTest.SwapLine.swapReg_exists <;> assumption)
end _root_.GlobalTheory.T
