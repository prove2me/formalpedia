-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:40.549164+00:00
-- url     : https://prove2.me/submissions/6f8d4a0e-c3cd-4413-ae91-5361f6bb11f4

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_00.hex_66.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f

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
theorem _root_.solution (y : T.RobbaExt ρ0) (σ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 σ (y - T.liftExt ρ0 (T.divStep hξ hr y).z (T.divStep hξ hr y).hV) =
      max (T.ptRad ξ) σ * T.extNorm ρ0 σ (T.divStep hξ hr y).next := by
  have e : y - T.liftExt ρ0 (T.divStep hξ hr y).z (T.divStep hξ hr y).hV =
      T.ξExt ξ ρ0 * (T.divStep hξ hr y).next := sub_eq_iff_eq_add'.2 (T.divStep hξ hr y).eq
  rw [e, extNorm_mul, T.extNorm_ξExt hξ]
end GroundTheory.PAdicHodge.TeichLift
