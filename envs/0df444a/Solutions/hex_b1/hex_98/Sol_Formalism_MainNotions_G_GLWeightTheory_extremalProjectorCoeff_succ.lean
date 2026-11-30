-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.extremalProjectorCoeff_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:15:55.558315+00:00
-- url     : https://prove2.me/submissions/e33e7e4f-5292-48b6-a5b8-ed8f6bee58c1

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
theorem _root_.solution [CharZero K] (m q : ℕ) :
    extremalProjectorCoeff K m (q + 1) * (((q + 1 : ℕ) : K) * (2 * ((0 : ℕ) : K) + (m : K) + ((q + 1 : ℕ) : K))) = - extremalProjectorCoeff K m q := by
  unfold extremalProjectorCoeff
  rw [show q + 1 + m = (q + m) + 1 by omega, Nat.factorial_succ (q + m), Nat.factorial_succ q]
  have h3 : ((q + m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (q.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : ((q + m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6 : ((q + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h5 h6 ⊢
  field_simp
  ring
end Formalism.MainNotions.G.GLWeightTheory
