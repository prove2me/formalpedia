-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagToTilde__Edag_7a086a15d8bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:18:07.823392+00:00
-- url     : https://prove2.me/submissions/895d10f2-5ac4-4a0c-9ec7-3bec1d4fc3b0

import Mathlib
import Definitions.hex_0c.hex_0a.Def_GroundTheory_PAdicHodge_SlopeFiltration
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV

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
open GroundTheory.PAdicHodge.TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution : T.edagToTilde (πEdag T) = T.πTilde := rfl
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
