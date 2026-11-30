-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.invariant_projection_kills_operators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:37.374732+00:00
-- url     : https://prove2.me/submissions/13c695d5-d92c-42c8-89eb-42fdaacda130

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_00.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_zero_killed_by_operators
import Theorems.hex_4f.hex_94.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_range_trivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : OperatorsKillInvariantProjection := by
  intro n K V _ _ _ _ _ E hE P hP x a b
  exact isotypic_zero_killed_by_operators E hE _ (invariant_projection_range_trivial D h2 E hE P hP x) a b
end Formalism.MainNotions.G.GLWeightTheory
