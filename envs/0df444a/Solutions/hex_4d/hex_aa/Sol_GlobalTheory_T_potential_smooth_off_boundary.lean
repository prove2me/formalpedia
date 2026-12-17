-- Prove2me | solution 1 for GlobalTheory.T.potential_smooth_off_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:29.884458+00:00
-- url     : https://prove2.me/submissions/2422bc00-06e4-42fc-b15d-774f571e5256

import Mathlib
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_62.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundaryStatement
import Theorems.hex_c1.hex_14.Thm_GlobalTheory_HodgeChgSmooth_smoothOn_ph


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
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c u σ, ((T.M c).A σ).SmoothOn ((T.M c).Z σ)ᶜ ((T.F c).ph u σ) := by
  first | exact @GlobalTheory.HodgeChgSmooth.smoothOn_ph | exact GlobalTheory.HodgeChgSmooth.smoothOn_ph | (intros; apply GlobalTheory.HodgeChgSmooth.smoothOn_ph <;> assumption)
end _root_.GlobalTheory.T
