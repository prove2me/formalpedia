-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.restriction_compat_operator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:45:50.746412+00:00
-- url     : https://prove2.me/submissions/e8709d0b-bee7-46aa-9a97-c77e33c40f87

import Definitions.hex_18.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EnvelopingMonoidPreservesStable
import Definitions.hex_b8.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesLattice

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (W : Submodule K V) (hW : ∀ a b, ∀ z ∈ W, E a b z ∈ W) (a b : Fin n) :
    IsRestrictionOfAlt W (restrictOperators E W hW a b) (E a b) := fun _ => rfl
end Formalism.MainNotions.G.GLWeightTheory
