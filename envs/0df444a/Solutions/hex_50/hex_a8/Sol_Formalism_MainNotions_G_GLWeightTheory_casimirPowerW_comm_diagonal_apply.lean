-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_comm_diagonal_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:23.767388+00:00
-- url     : https://prove2.me/submissions/7f6ba46b-4bd2-4831-92d0-72ee25080460

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Theorems.hex_7f.hex_fd.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_comm_diagonal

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
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (c : Fin n) (q : ℕ) (y : V) :
    E c c (casimirPower E c (Iio c) q y) = casimirPower E c (Iio c) q (E c c y) := by
  rw [← Module.End.mul_apply, casimirPowerW_comm_diagonal hE c q, Module.End.mul_apply]
end Formalism.MainNotions.G.GLWeightTheory
