-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_coe__Unit_108fa2d109ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:41:51.644628+00:00
-- url     : https://prove2.me/submissions/b8c6539c-986e-4e11-974c-1789a0ed1600

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits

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
open Module PhiModule
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
  [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : ((πUnit T : T.RobbaTildeˣ) : T.RobbaTilde) = T.πTilde := IsUnit.unit_spec _
end GroundTheory.PAdicHodge.TeichLift
