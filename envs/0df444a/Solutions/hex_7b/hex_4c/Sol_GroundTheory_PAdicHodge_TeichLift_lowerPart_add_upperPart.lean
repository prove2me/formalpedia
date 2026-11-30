-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.lowerPart_add_upperPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:30.545283+00:00
-- url     : https://prove2.me/submissions/98b0e968-79b2-4f5e-a088-7260384a0b4e

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Theorems.hex_c1.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_eq_num_mul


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (b : T.B) : T.lowerPart b + T.upperPart b = b := by
  rw [lowerPart, upperPart, ← add_mul, ← map_add, add_sub_cancel, ← T.eq_num_mul]
end GroundTheory.PAdicHodge.TeichLift
