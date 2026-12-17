-- Prove2me | solution 1 for GlobalTheory.T.topDegreeFormCoeff_chernPoly_eq_polarised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:31.711629+00:00
-- url     : https://prove2.me/submissions/5ef20722-8c0f-4e9e-a41e-66f684a0f2dc

import Mathlib
import Definitions.hex_c0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarised
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_18.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarisedStatement
import Theorems.hex_a5.hex_04.Thm_GlobalTheory_GoodTop_topCoeff_chernPoly_eq_mixTop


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
theorem _root_.solution : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (v : V n), topCoeff (chernPoly G v n) = mixTop fun _ => curvAt G v := by
  first | exact @GlobalTheory.GoodTop.topCoeff_chernPoly_eq_mixTop | exact GlobalTheory.GoodTop.topCoeff_chernPoly_eq_mixTop | (intros; apply GlobalTheory.GoodTop.topCoeff_chernPoly_eq_mixTop <;> assumption)
end _root_.GlobalTheory.T
