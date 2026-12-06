-- Prove2me | solution 1 for GlobalTheory.T.hasTopFormChartIntegral_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:25:55.131399+00:00
-- url     : https://prove2.me/submissions/19c0cb81-21a6-45b4-b3e9-11cf9f441612

import Mathlib
import Definitions.hex_88.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTopFormChartIntegralZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_09.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTopFormChartIntegralZeroStatement
import Theorems.hex_2d.hex_c5.Thm_GlobalTheory_GoodTop_hasInt_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {Y κ : Type} [TopologicalSpace Y] [MeasurableSpace Y] (e : κ → OpenPartialHomeomorph Y (V n)) (S : Set Y), HasInt e (fun _ _ => 0) S 0 := by
  first | exact @GlobalTheory.GoodTop.hasInt_zero | exact GlobalTheory.GoodTop.hasInt_zero | (intros; apply GlobalTheory.GoodTop.hasInt_zero <;> assumption)
end _root_.GlobalTheory.T
