-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyConj_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:59.751352+00:00
-- url     : https://prove2.me/submissions/a3b49954-095e-4f51-8172-49e53ecf4d15

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction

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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (g h : G) (x : cohomology (Rep.res N.subtype A) n) :
    (cohomologyConj A N n (g * h)).hom x =
      (cohomologyConj A N n g).hom ((cohomologyConj A N n h).hom x) := by
  rw [cohomologyConj_mul]
  rfl
end GroundTheory.ProfCoh
