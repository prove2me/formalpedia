-- Prove2me | solution 2 for GroundTheory.GroupCoh.mem_normRangeInvariants_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:28:03.944022+00:00
-- url     : https://prove2.me/submissions/86e20896-f0ff-45e0-8b54-034a40573e20

import Mathlib
import Definitions.hex_61.hex_c2.Def_GroundTheory_TateCohomology_ModuleHomologyData
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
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
open CategoryTheory Limits Representation groupCohomology groupHomology
universe u
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
theorem solution (M : Rep.{u} R G) (x : M.ρ.invariants) :
    x ∈ normRangeInvariants M ↔ ∃ m, M.ρ.norm m = x := by 
  exact Iff.rfl
