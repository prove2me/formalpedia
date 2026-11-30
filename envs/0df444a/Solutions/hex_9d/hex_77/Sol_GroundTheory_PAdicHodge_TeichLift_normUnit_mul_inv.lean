-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.normUnit_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:30.399947+00:00
-- url     : https://prove2.me/submissions/f8ac146f-b15e-4b1f-a1cf-fd5e4b059207

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_92.hex_98.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1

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
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (ρ0 : Set.Ioo (0 : ℝ) 1) : T.normUnit hξ ρ0 * T.normUnitInv (ξ := ξ) ρ0 = 1 := by
  rw [normUnit, normUnitInv, ← Completion.coe_mul, ← Completion.coe_one]
  congr 1
  apply Subtype.ext
  have hinv := IsLocalization.Away.mul_invSelf (S := T.B) T.π
  have hV := congrArg (algebraMap Γ T.B) (T.ξtail_mul_vInv hξ)
  rw [map_mul, map_one] at hV
  show algebraMap Γ T.B (T.vInv hξ) * IsLocalization.Away.invSelf T.π *
    (algebraMap Γ T.B (T.ξtail ξ) * algebraMap Γ T.B T.π) = 1
  linear_combination (algebraMap Γ T.B (T.ξtail ξ : Γ) * algebraMap Γ T.B (T.vInv hξ : Γ)) * hinv +
    hV
end GroundTheory.PAdicHodge.TeichLift
