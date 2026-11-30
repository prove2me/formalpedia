-- Prove2me | solution 1 for GlobalTheory.T.log_bounded_locally_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:38.99648+00:00
-- url     : https://prove2.me/submissions/67e9bdc9-4653-4ecf-b2d5-8091392bb228

import Mathlib
import Definitions.hex_86.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundedLocallyIntegrable
import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_52.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundedLocallyIntegrableStatement
import Theorems.hex_e3.hex_fd.Thm_GlobalTheory_Mean4O_locallyIntegrableOn_of_log_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X), IsBd A Z r Om → ∀ (u : X → ℝ) (C : ℝ), A.SmoothOn Zᶜ u → (∀ x, x ∉ Z → |u x| ≤ C * Real.log (r x)) → ∀ j, MeasureTheory.LocallyIntegrableOn (u ∘ (A.chart j).symm) (A.chart j).target MeasureTheory.volume := by
  first | exact @GlobalTheory.Mean4O.locallyIntegrableOn_of_log_bound | exact GlobalTheory.Mean4O.locallyIntegrableOn_of_log_bound | (intros; apply GlobalTheory.Mean4O.locallyIntegrableOn_of_log_bound <;> assumption)
end _root_.GlobalTheory.T
