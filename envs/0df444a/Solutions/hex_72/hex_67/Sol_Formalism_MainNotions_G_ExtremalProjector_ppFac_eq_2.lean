-- Prove2me | solution 2 for Formalism.MainNotions.G.ExtremalProjector.ppFac_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:21:58.194051+00:00
-- url     : https://prove2.me/submissions/bee13e29-aa81-4791-bb2f-7d66803d0a8a

import Definitions.hex_f8.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem solution (E : GLOps n K V) (mu : Fin n → ℤ) (a b : Fin n) (T : ℕ) :
    ppFac E mu a b T = pf E a b (mu a - mu b + ((b : ℤ) - (a : ℤ))).toNat T := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
