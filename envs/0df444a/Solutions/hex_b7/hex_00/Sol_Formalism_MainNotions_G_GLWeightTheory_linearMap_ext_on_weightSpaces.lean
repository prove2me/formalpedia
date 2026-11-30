-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.linearMap_ext_on_weightSpaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:41.073915+00:00
-- url     : https://prove2.me/submissions/569de691-3236-4465-809f-84840e575357

import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport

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
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {V' : Type} [AddCommGroup V'] [Module K V'] (E : GLOps n K V) (hE : IsGLRep E)
    (f g : V →ₗ[K] V') (h : ∀ mu, ∀ x ∈ weightSp E mu, f x = g x) : f = g := by
  have hle : (⨆ mu, weightSp E mu) ≤ LinearMap.eqLocus f g := iSup_le fun mu x hx => h mu x hx
  ext x
  have : x ∈ (⨆ mu, weightSp E mu) := by rw [hE.2.2]; trivial
  exact hle this
end Formalism.MainNotions.G.GLWeightTheory
