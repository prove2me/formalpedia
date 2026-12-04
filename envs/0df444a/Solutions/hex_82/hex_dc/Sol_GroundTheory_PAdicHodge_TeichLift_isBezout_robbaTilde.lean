-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isBezout_robbaTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:46.061156+00:00
-- url     : https://prove2.me/submissions/f4768422-7550-4af6-88ec-9e38e3659a10

import Mathlib
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Definitions.hex_ef.hex_71.Def_GroundTheory_PAdicHodge_ExtRobba
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Theorems.hex_70.hex_76.Thm_GroundTheory_PAdicHodge_TeichLift_rootExists
import Theorems.hex_2a.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_isBezout_of_rootExists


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
theorem _root_.solution : IsBezout T.RobbaTilde := T.isBezout_of_rootExists T.rootExists
end GroundTheory.PAdicHodge.TeichLift
