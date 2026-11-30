-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_le_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:34:17.507858+00:00
-- url     : https://prove2.me/submissions/9f5eb699-3c96-4b56-902e-38e4d61a8f7c

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_01.hex_3c.Thm_Formalism_MainNotions_G_GLWeightTheory_envelopingMonoid_preserves_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
variable {E}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {T : Submodule K V} (hT : IsStableUnderOperators E T) {x : V} (hx : x ∈ T) : generatedSubmodule E x ≤ T := by
  rw [generatedSubmodule, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  exact envelopingMonoid_preserves_stable hT hu hx
end Formalism.MainNotions.G.GLWeightTheory
