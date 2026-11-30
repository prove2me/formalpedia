-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.commutator_triple_product_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:10.872055+00:00
-- url     : https://prove2.me/submissions/53c6b312-1f4d-4009-889b-b0f4d56ee74b

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz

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
theorem _root_.solution {R : Type*} [Ring R] (A F W G : R) :
    A * (F * W * G) - (F * W * G) * A =
      (A * F - F * A) * W * G + F * (A * W - W * A) * G + F * W * (A * G - G * A) := by
  noncomm_ring
end Formalism.MainNotions.G.GLWeightTheory
