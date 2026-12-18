-- Prove2me | solution 1 for GlobalTheory.T.truncated_potential_log_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:34:40.862488+00:00
-- url     : https://prove2.me/submissions/56a05873-82db-4d02-8d1d-2d1ad53ca3a6

import Mathlib
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowth
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowthStatement
import Theorems.hex_51.hex_92.Thm_GlobalTheory_InterpMetricLog_abs_phR_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, ∃ C : ℝ, ∀ u σ x, x ∉ (T.M c).Z σ → ∀ R : ℝ, 2 ≤ R → |(T.F c).phR R u σ x| ≤ C * ‖u‖ * Real.log ((T.M c).r σ x) := by
  first | exact @GlobalTheory.InterpMetricLog.abs_phR_le | exact GlobalTheory.InterpMetricLog.abs_phR_le | (intros; apply GlobalTheory.InterpMetricLog.abs_phR_le <;> assumption)
end _root_.GlobalTheory.T
