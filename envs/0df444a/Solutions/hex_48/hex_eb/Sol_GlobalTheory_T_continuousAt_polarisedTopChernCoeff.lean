-- Prove2me | solution 1 for GlobalTheory.T.continuousAt_polarisedTopChernCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:43:33.103529+00:00
-- url     : https://prove2.me/submissions/c3caa28d-4eaf-4fed-a126-edf92dae69a9

import Mathlib
import Definitions.hex_c2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPolarisedTopChernCoeff
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_bc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPolarisedTopChernCoeffStatement
import Theorems.hex_74.hex_93.Thm_GlobalTheory_GoodTop_continuousAt_mixTop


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
theorem _root_.solution : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] {K : V n → Fin n → EndValuedForm11Coeffs n r} {v : V n}, (∀ i a b p q, ContinuousAt (fun x => K x i a b p q) v) → ContinuousAt (fun x => mixTop (K x)) v := by
  first | exact @GlobalTheory.GoodTop.continuousAt_mixTop | exact GlobalTheory.GoodTop.continuousAt_mixTop | (intros; apply GlobalTheory.GoodTop.continuousAt_mixTop <;> assumption)
end _root_.GlobalTheory.T
