-- Prove2me | solution 1 for GlobalTheory.T.integrableOn_offCoordinateHyperplanes_of_poincareBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:07.716952+00:00
-- url     : https://prove2.me/submissions/d87620a9-7569-4b9c-a347-bfd03936afb6

import Mathlib
import Definitions.hex_df.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBo
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBoStatement
import Theorems.hex_c3.hex_8f.Thm_GlobalTheory_GoodTop_integrableOn_offHyp_of_norm_le_poin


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
theorem _root_.solution : ∀ {n : ℕ} (S : Finset (Fin n)) (U K : Set (V n)) (g : V n → ℂ) (C : ℝ), IsOpen U → IsCompact K → K ⊆ U → (∀ v ∈ U, ∀ a ∈ S, ‖v a‖ ≤ 1 / 2) → ContinuousOn g (offHyp S U) → (∀ v ∈ offHyp S U, v ∉ K → g v = 0) → (∀ v ∈ offHyp S U, v ∈ K → ‖g v‖ ≤ C * ∏ a, (poinWt S v a)⁻¹ ^ 2) → IntegrableOn g (offHyp S U) := by
  first | exact @GlobalTheory.GoodTop.integrableOn_offHyp_of_norm_le_poin | exact GlobalTheory.GoodTop.integrableOn_offHyp_of_norm_le_poin | (intros; apply GlobalTheory.GoodTop.integrableOn_offHyp_of_norm_le_poin <;> assumption)
end _root_.GlobalTheory.T
