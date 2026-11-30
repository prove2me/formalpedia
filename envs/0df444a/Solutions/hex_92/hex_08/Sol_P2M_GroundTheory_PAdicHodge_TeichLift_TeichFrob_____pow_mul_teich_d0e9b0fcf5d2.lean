-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_____pow_mul_teich_d0e9b0fcf5d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:17.771477+00:00
-- url     : https://prove2.me/submissions/45f5a81a-60d9-452c-b6fa-b525d3c3b76b

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_df.hex_85.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___teich_e8ee80d2fbbd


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
theorem _root_.solution (n : ℕ) (c : L) :
    F.φ (T.π ^ n * T.teich c) = T.π ^ n * (F.u ^ n * T.teich (c ^ p ^ F.a)) := by
  rw [map_mul, map_pow, F.φ_π, F.φ_teich]; ring
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
