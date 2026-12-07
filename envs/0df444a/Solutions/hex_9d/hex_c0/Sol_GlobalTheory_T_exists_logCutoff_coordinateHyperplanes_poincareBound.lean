-- Prove2me | solution 1 for GlobalTheory.T.exists_logCutoff_coordinateHyperplanes_poincareBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:23.390645+00:00
-- url     : https://prove2.me/submissions/606c0b26-0d26-4e95-b44f-71b620c3ff48

import Mathlib
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffCoordinateHyperplanesPoincareBoun
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_da.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffCoordinateHyperplanesPoincareBounStatement
import Theorems.hex_12.hex_ac.Thm_GlobalTheory_GoodTop_exists_logCutoff_hyperplanes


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
theorem _root_.solution : ∀ {n : ℕ} (S : Finset (Fin n)), ∃ (C : ℝ) (χ : ℕ → V n → ℝ), (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k v, 0 ≤ χ k v ∧ χ k v ≤ 1) ∧ (∀ k v, (∃ a ∈ S, v a = 0) → χ k =ᶠ[𝓝 v] fun _ => 0) ∧ (∀ v : V n, (∀ a ∈ S, v a ≠ 0) → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 v] fun _ => 1) ∧ ∀ k v b, ‖dbar (fun x => (χ k x : ℂ)) v (coordVec b)‖ * poinWt S v b ≤ C := by
  first | exact @GlobalTheory.GoodTop.exists_logCutoff_hyperplanes | exact GlobalTheory.GoodTop.exists_logCutoff_hyperplanes | (intros; apply GlobalTheory.GoodTop.exists_logCutoff_hyperplanes <;> assumption)
end _root_.GlobalTheory.T
