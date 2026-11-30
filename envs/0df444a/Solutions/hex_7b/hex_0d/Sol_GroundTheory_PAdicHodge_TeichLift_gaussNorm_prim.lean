-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:15.716637+00:00
-- url     : https://prove2.me/submissions/eda8d0e7-e2cd-4007-9605-23d00935ea12

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Theorems.hex_22.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_prim_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    gaussNorm (T.zcoeff (ξ : Γ)) ρ = max ‖T.coeff (ξ : Γ) 0‖ ρ := by
  have hc := T.convergesAt_of_mem_int ξ.2 hρ0 hρ1
  refine le_antisymm (gaussNorm_le fun n => ?_) (max_le ?_ ?_)
  · rcases lt_or_ge n 0 with hn | hn
    · rw [T.zcoeff_of_neg _ hn, norm_zero, zero_mul]; exact le_max_of_le_right hρ0.le
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [T.zcoeff_natCast, zpow_natCast]
    rcases k with _ | k
    · simp
    · refine le_max_of_le_right ?_
      calc ‖T.coeff (ξ : Γ) (k + 1)‖ * ρ ^ (k + 1) ≤ 1 * ρ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (T.norm_coeff_prim_le hξ _) (by positivity)
        _ ≤ ρ := by rw [one_mul]; exact pow_le_of_le_one hρ0.le hρ1.le (by omega)
  · have := hc.le_gaussNorm 0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, T.zcoeff_natCast, zpow_natCast, pow_zero,
      mul_one] at this
    exact this
  · have := hc.le_gaussNorm 1
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, T.zcoeff_natCast, hξ.norm_coeff_one, one_mul,
      Nat.cast_one, zpow_one] at this
    exact this
end GroundTheory.PAdicHodge.TeichLift
