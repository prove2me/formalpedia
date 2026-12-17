-- Prove2me | solution 1 for GlobalTheory.T.smooth_green_potential_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:46:37.115837+00:00
-- url     : https://prove2.me/submissions/aa47bad0-9c74-45d3-82c8-3b1b2875dbcd

import Mathlib
import Definitions.hex_14.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeight
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeightStatement
import Theorems.hex_6e.hex_88.Thm_GlobalTheory_InterpChgSmooth_smooth_phR_of_exp_two_le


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
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, ∀ R : ℝ, Real.exp 2 ≤ R → ∀ w : Wt O.Y,
    (T.M c).Smooth ((T.F c).phR R w) := by
  first | exact @GlobalTheory.InterpChgSmooth.smooth_phR_of_exp_two_le | exact GlobalTheory.InterpChgSmooth.smooth_phR_of_exp_two_le | (intros; apply GlobalTheory.InterpChgSmooth.smooth_phR_of_exp_two_le <;> assumption)
end _root_.GlobalTheory.T
