-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.rootExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:06:05.959155+00:00
-- url     : https://prove2.me/submissions/83516969-86b1-4828-a47c-f68e4b10ccbe

import Mathlib
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Definitions.hex_ef.hex_71.Def_GroundTheory_PAdicHodge_ExtRobba
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Theorems.hex_ee.hex_d9.Thm_GroundTheory_PAdicHodge_TeichLift_exists_point_dvd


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  [IsAlgClosed L] [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : T.RootExists := fun _ _ hx _ hr0 hrρ hm => T.exists_point_dvd hx hr0 hrρ hm
end GroundTheory.PAdicHodge.TeichLift
