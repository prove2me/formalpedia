-- Prove2me | solution 2 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.edagEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:22.799828+00:00
-- url     : https://prove2.me/submissions/37c63e6c-c22e-446f-b5ef-51e235de3936

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
theorem solution (b : T.Edag) : (F.edagEquiv b : T.B) = F.toB (b : T.B) := by 
  rfl
