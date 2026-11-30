-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift__Ext_pow_eq_ofAll_b381a5ec6797
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:41.561132+00:00
-- url     : https://prove2.me/submissions/1acaa071-5046-4daa-9840-8042c4f98f8f

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt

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
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (c : ℕ) (σ : Set.Ioo (0 : ℝ) 1) :
    T.πExt σ ^ c = T.ofAll _ (convAll_π_pow c) σ := by
  induction c with
  | zero =>
    rw [pow_zero, ofAll, ← Completion.coe_one]
    congr 1
  | succ c ih =>
    rw [pow_succ, ih, πExt, ofAll, ofAll, ← Completion.coe_mul]
    congr 1
end GroundTheory.PAdicHodge.TeichLift
