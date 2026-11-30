-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.gn_sub_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:37.096376+00:00
-- url     : https://prove2.me/submissions/9c32a60a-e47a-46c3-91a3-ec26d0049c2e

import Mathlib
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Theorems.hex_65.hex_a3.Thm_GroundTheory_PAdicHodge_WittTilt_exists_eq_pow_mul_of_mem
import Theorems.hex_b0.hex_0a.Thm_GroundTheory_PAdicHodge_WittTilt_gn_p_pow_mul
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_ec.hex_cb.Thm_GroundTheory_PAdicHodge_WittTilt_gn_acrisZero_le_one
import Theorems.hex_6a.hex_1d.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_pos
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector Laurent ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (hp0 : ‖(p : K)‖ ≤ ρ) (hρ1 : ρ < 1) {c₁ c₂ : ACrisZero K p} {N : ℕ}
    (h : algebraMap _ (ACris K p) c₁ - algebraMap _ (ACris K p) c₂ ∈
      Ideal.span {(p : ACris K p) ^ N}) :
    gn K p ρ ((c₁ : 𝔸) - c₂) ≤ ρ ^ N := by
  have hρ0 : 0 < ρ := norm_p_pos.trans_le hp0
  obtain ⟨z, hz⟩ := exists_eq_pow_mul_of_mem h
  have e : (c₁ : 𝔸) - c₂ = (p : 𝔸) ^ N * z := by
    rw [← Subalgebra.coe_sub, hz]; simp
  rw [e, gn_p_pow_mul hρ0 hρ1]
  exact mul_le_of_le_one_right (pow_nonneg hρ0.le N) (gn_acrisZero_le_one hp0 hρ0 hρ1 z.2)
end GroundTheory.PAdicHodge.WittTilt
