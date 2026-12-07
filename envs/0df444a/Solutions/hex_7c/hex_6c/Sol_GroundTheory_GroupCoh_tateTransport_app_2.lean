-- Prove2me | solution 2 for GroundTheory.GroupCoh.tateTransport_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:37.985778+00:00
-- url     : https://prove2.me/submissions/337e411b-0ead-4212-b01b-05489031a0d4

import Mathlib
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
import Definitions.hex_7d.hex_e4.Def_GroundTheory_TateCohomology_TateZeroClass
import Definitions.hex_4c.hex_66.Def_GroundTheory_TateCohomology_TateTransport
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
open CategoryTheory Limits Rep groupCohomology groupHomology
universe u
variable {k H K : Type u} [CommRing k] [Group H] [Group K]
variable [Fintype H] [Fintype K] (e : H ≃* K)
theorem solution (n : ℤ) (B : Rep.{u} k K) :
    (tateTransport e n).app B = HomologicalComplex.homologyMap (tateTransportComplex e B) n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
