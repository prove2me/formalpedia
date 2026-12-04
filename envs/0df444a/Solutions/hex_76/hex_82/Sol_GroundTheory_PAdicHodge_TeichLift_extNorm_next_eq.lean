-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_next_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:44:22.218611+00:00
-- url     : https://prove2.me/submissions/3a2a92d8-375a-42a0-af99-c387df9179e9

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_a2.hex_62.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_liftExt
import Theorems.hex_9e.hex_7d.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_next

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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)
variable {hξ hr}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (y : T.RobbaExt ρ0)
    (hlt : ‖T.ptEval hξ hr y‖ < T.extNorm ρ0 (T.ptRadIoc hξ hr) y) :
    T.ptRad ξ * T.extNorm ρ0 (T.ptRadIoc hξ hr) (T.divStep hξ hr y).next =
      T.extNorm ρ0 (T.ptRadIoc hξ hr) y := by
  have h := T.extNorm_next (hξ := hξ) (hr := hr) y (T.ptRadIoc hξ hr)
  rw [show ((T.ptRadIoc hξ hr : Set.Ioc (0 : ℝ) ρ0) : ℝ) = T.ptRad ξ from rfl, max_self] at h
  rw [← h]
  refine T.extNorm_eq_of_lt ?_
  rw [sub_sub_cancel, T.extNorm_liftExt _ _ (T.divStep hξ hr y).hred, (T.divStep hξ hr y).hz]
  exact hlt
end GroundTheory.PAdicHodge.TeichLift
