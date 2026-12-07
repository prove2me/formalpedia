-- Prove2me | solution 2 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:17.917327+00:00
-- url     : https://prove2.me/submissions/78f7ce1e-f186-40b7-bcf4-0b1650e487ec

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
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
variable (F G : T.TeichFrob)
theorem solution (d : ℕ) : F.pow (d + 1) = F.comp (F.pow d) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
