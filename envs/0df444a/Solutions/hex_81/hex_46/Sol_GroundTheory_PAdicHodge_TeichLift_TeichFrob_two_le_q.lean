-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.two_le_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:44:19.205202+00:00
-- url     : https://prove2.me/submissions/8d8aceba-78bc-4523-a28f-246d51db0f8f

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne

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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) : 2 ≤ p ^ F.a :=
  hp.out.two_le.trans (Nat.le_self_pow ha.ne' p)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
