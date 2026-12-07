-- Prove2me | solution 2 for GroundTheory.GroupCoh.hom_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:28:26.238599+00:00
-- url     : https://prove2.me/submissions/b6c6d0df-9883-400a-aef3-8253d01021a0

import Mathlib
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k H : Type u} [CommRing k] [Group H] {A B : Rep.{u} k H}
theorem solution (f : A ⟶ B) : f.hom 0 = 0 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
