-- Prove2me | solution 2 for GroundTheory.Automorphic.mem_latticeDual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:55.799961+00:00
-- url     : https://prove2.me/submissions/72a83a6a-5f1b-43c3-9522-b5381fc85003

import Mathlib
import Definitions.hex_f5.hex_4f.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Submodule
open scoped RealInnerProductSpace
universe u
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
theorem solution {L : AddSubgroup X} {y : X} :
    y ∈ latticeDual L ↔ ∀ x ∈ L, ∃ n : ℤ, ⟪y, x⟫ = n := by 
  exact Iff.rfl
