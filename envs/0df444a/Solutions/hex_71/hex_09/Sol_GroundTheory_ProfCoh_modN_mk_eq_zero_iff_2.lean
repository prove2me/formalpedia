-- Prove2me | solution 2 for GroundTheory.ProfCoh.modN_mk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:43.145923+00:00
-- url     : https://prove2.me/submissions/659e1c9e-3252-4a82-9ab5-ef562fa5a450

import Mathlib
import Definitions.hex_ca.hex_9b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveDefs
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
universe u v
open Representation
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (n : ℕ)
theorem solution (x : A) :
    (Submodule.Quotient.mk x : ModN A n) = 0 ↔ ∃ y : A, n • y = x := by 
  first | exact Iff.rfl | rfl | simp
