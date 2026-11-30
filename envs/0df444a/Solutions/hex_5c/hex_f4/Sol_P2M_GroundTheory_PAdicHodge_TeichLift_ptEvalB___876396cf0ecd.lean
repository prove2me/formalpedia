-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptEvalB___876396cf0ecd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:29:09.806199+00:00
-- url     : https://prove2.me/submissions/480314a2-a0d6-487f-a82e-a2ff5b6e9bff

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Theorems.hex_ae.hex_1d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e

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
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : T.ptEvalB hξ (algebraMap Γ T.B ξ) = 0 := by
  rw [ptEvalB_algebraMap, ptE_ξ]
end GroundTheory.PAdicHodge.TeichLift
