-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__InvExt_9ce92caa5aa6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:43:12.658155+00:00
-- url     : https://prove2.me/submissions/8a994909-6ead-479b-ab85-e497017026a5

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Theorems.hex_cd.hex_6d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_bc035c659e60
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993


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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (P : T.Pt) (hr : T.ptRad P.1 ≤ ρ0) :
    T.ptEval P.2 hr (T.πInvExt ρ0) = (T.ptPi P.2)⁻¹ := by
  have h := congrArg (T.ptEval P.2 hr) (T.πExt_mul_πInvExt ρ0)
  rw [map_mul, map_one, ptEval_πExt] at h
  exact eq_inv_of_mul_eq_one_right h
end GroundTheory.PAdicHodge.TeichLift
