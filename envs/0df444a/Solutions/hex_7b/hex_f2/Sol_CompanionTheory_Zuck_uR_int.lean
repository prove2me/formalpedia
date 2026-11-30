-- Prove2me | solution 1 for CompanionTheory.Zuck.uR_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:51.618918+00:00
-- url     : https://prove2.me/submissions/d19a8f3c-2b83-4123-b50f-a46359ba942c

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace CompanionTheory.Zuck
theorem _root_.solution (F : FRep k r) (g : Mx k r) : uR F.ι * F.ρ g = (F.tens (triv k r)).ρ g * uR F.ι := by
  ext ⟨i, u⟩ d
  cases u
  simp [Matrix.mul_apply, uR, FRep.tens, triv, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
end CompanionTheory.Zuck
