-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_comm_lower_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:32.688476+00:00
-- url     : https://prove2.me/submissions/2324e149-d116-44c4-b426-bca0b3a0c508

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Theorems.hex_44.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_comm_lower_block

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
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (c a b : Fin n) (ha : a < c) (hb : b < c) (q : ℕ)
    (y : V) : E a b (casimirPower E c (Iio c) q y) = casimirPower E c (Iio c) q (E a b y) := by
  rw [← Module.End.mul_apply, casimirPowerW_comm_lower_block hE c a b ha hb q, Module.End.mul_apply]
end Formalism.MainNotions.G.GLWeightTheory
