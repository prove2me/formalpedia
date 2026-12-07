-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.ColumnFamilies.qb_prod_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:39:31.273718+00:00
-- url     : https://prove2.me/submissions/77b82669-63a0-40c8-a45a-6dc1f432ad6d

import Definitions.hex_0b.hex_63.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_BCoreW
import Definitions.hex_90.hex_1a.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_BCoreT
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
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ}
theorem solution {κ G : Type*} [AddCommMonoid G] (s : Finset κ) (f : κ → G) :
    ∏ x ∈ s, (AddMonoidAlgebra.single (f x) (1 : ℤ)) = AddMonoidAlgebra.single (∑ x ∈ s, f x) 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
