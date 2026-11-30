-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_WS_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:34:15.971589+00:00
-- url     : https://prove2.me/submissions/a5b3f00e-b991-4def-bdad-cb7d74774302

import Definitions.hex_d2.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) {S : Set (Fin n → ℤ)} {ν : Fin n → ℤ} (h : ν ∈ S) :
    weightSp E ν ≤ cr_WS E S := by
  unfold cr_WS
  exact le_iSup₂ (f := fun ν (_ : ν ∈ S) => weightSp E ν) ν h
end Formalism.MainNotions.G.GLWeightTheory
