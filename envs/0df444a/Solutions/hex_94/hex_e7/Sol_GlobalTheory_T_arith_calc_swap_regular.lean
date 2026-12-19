-- Prove2me | solution 1 for GlobalTheory.T.arith_calc_swap_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:31:41.711716+00:00
-- url     : https://prove2.me/submissions/c7a8d5d0-e2bf-457b-a9ef-7495fb93ccfe

import Mathlib
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegular
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegularStatement
import Theorems.hex_d7.hex_dd.Thm_GlobalTheory_BlockPoint_swapReg_swapG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ArCalc → SwapReg swapG := by
  first | exact @GlobalTheory.BlockPoint.swapReg_swapG | exact GlobalTheory.BlockPoint.swapReg_swapG | (intros; apply GlobalTheory.BlockPoint.swapReg_swapG <;> assumption)
end _root_.GlobalTheory.T
