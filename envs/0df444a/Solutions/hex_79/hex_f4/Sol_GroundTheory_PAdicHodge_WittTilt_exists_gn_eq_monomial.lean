-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.exists_gn_eq_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:49.572016+00:00
-- url     : https://prove2.me/submissions/76b250fa-126f-4cd5-a8c3-10d7d0b564df

import Mathlib
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Theorems.hex_1f.hex_25.Thm_GroundTheory_PAdicHodge_WittTilt_norm_coeffB_toB_le_one
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_85.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_mem
import Theorems.hex_d9.hex_66.Thm_GroundTheory_PAdicHodge_Laurent_ne_zero_of_mem_domSet
import Theorems.hex_7b.hex_3b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_highIndex_lt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_02.hex_72.Thm_GroundTheory_PAdicHodge_WittTilt_convergesAt_toB
import Theorems.hex_49.hex_c1.Thm_GroundTheory_PAdicHodge_WittTilt_gn_pos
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
open _root_.WittVector Laurent Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝔸" => Localization.Away (p : AInf K p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution {z : 𝔸} (hz : z ≠ 0) {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    ∃ (β : ℝ) (i : ℤ) (ρ₃ : ℝ), 0 < β ∧ r₀ < ρ₃ ∧ ρ₃ < 1 ∧
      ∀ ρ ∈ Set.Icc r₀ ρ₃, gn K p ρ z = β * ρ ^ i := by
  set a := (teichLift K p).coeffB (toB K p z) with ha_def
  have hconv : ∀ ρ, 0 < ρ → ρ < 1 → ConvergesAt a ρ := fun ρ h0 h1 => convergesAt_toB z h0 h1
  have ha0 : a ≠ 0 := by
    intro h
    have := gn_pos (K := K) hr0 hr1 hz
    unfold gn at this
    rw [← ha_def, h] at this
    simp [gaussNorm] at this
  set i := highIndex a r₀
  have hi := highIndex_mem hr0 (hconv r₀ hr0 hr1) ha0
  set β := ‖a i‖ with hβ_def
  have hβ : 0 < β := norm_pos_iff.2 (ne_zero_of_mem_domSet hr0 (hconv r₀ hr0 hr1) ha0 hi)
  have hG : gaussNorm a r₀ = β * r₀ ^ i := hi.symm
  set ρt := (r₀ + 1) / 2 with hρt
  have hρt0 : 0 < ρt := by linarith
  have hρt1 : ρt < 1 := by linarith
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hβ hρt1
  have hev : ∀ᶠ ρ in 𝓝 r₀, ∀ n ∈ Finset.Ioc i (i + L), ‖a n‖ * ρ ^ n < β * ρ ^ i := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : ‖a n‖ * r₀ ^ n < β * r₀ ^ i := by
      rw [← hG]
      exact weight_lt_of_highIndex_lt hr0 (hconv r₀ hr0 hr1) ha0 (Finset.mem_Ioc.1 hn).1
    have hc : ContinuousAt (fun ρ : ℝ => β * ρ ^ i - ‖a n‖ * ρ ^ n) r₀ :=
      (continuousAt_const.mul (continuousAt_zpow₀ r₀ i (Or.inl hr0.ne'))).sub
        (continuousAt_const.mul (continuousAt_zpow₀ r₀ n (Or.inl hr0.ne')))
    filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.2 hlt))] with ρ hρ
    exact sub_pos.1 hρ
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨β, i, min (r₀ + δ / 2) ρt, hβ, lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt hρt1, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hr0.trans_le hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans_lt ((min_le_right _ _).trans_lt hρt1)
  have hρt' : ρ ≤ ρt := hρ.2.trans (min_le_right _ _)
  have hd : dist ρ r₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hρ.1])]
    linarith [hρ.2, min_le_left (r₀ + δ / 2) ρt]
  have hnear := hδf hd
  unfold gn
  rw [← ha_def]
  refine le_antisymm (gaussNorm_le fun n => ?_) ((hconv ρ hρ0 hρ1).le_gaussNorm i)
  rcases le_or_gt n i with hni | hni
  ·
    have h1 : ‖a n‖ * r₀ ^ n ≤ β * r₀ ^ i := hG ▸ (hconv r₀ hr0 hr1).le_gaussNorm n
    have hq : 1 ≤ ρ / r₀ := (one_le_div hr0).2 hρ.1
    have h2 : (ρ / r₀) ^ n ≤ (ρ / r₀) ^ i := zpow_le_zpow_right₀ hq hni
    have e1 : ‖a n‖ * ρ ^ n = (‖a n‖ * r₀ ^ n) * (ρ / r₀) ^ n := by
      rw [div_zpow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (zpow_ne_zero n hr0.ne')]
    have e2 : β * ρ ^ i = (β * r₀ ^ i) * (ρ / r₀) ^ i := by
      rw [div_zpow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (zpow_ne_zero i hr0.ne')]
    rw [e1, e2]
    exact mul_le_mul h1 h2 (zpow_nonneg (div_nonneg hρ0.le hr0.le) n)
      (mul_nonneg hβ.le (zpow_nonneg hr0.le i))
  · rcases le_or_gt n (i + L) with hnL | hnL
    · exact (hnear n (Finset.mem_Ioc.2 ⟨hni, hnL⟩)).le
    ·
      have h1 : ‖a n‖ * ρ ^ n ≤ ρ ^ n :=
        mul_le_of_le_one_left (zpow_nonneg hρ0.le n) (norm_coeffB_toB_le_one z n)
      have h2 : ρ ^ n = ρ ^ i * ρ ^ (n - i) := by rw [← zpow_add₀ hρ0.ne']; ring_nf
      have h3 : ρ ^ (n - i) ≤ ρ ^ (L : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (by omega)
      have h4 : ρ ^ (L : ℤ) ≤ ρt ^ L := by
        rw [zpow_natCast]; exact pow_le_pow_left₀ hρ0.le hρt' L
      have h5 : ρ ^ (n - i) ≤ β := (h3.trans h4).trans hL.le
      calc ‖a n‖ * ρ ^ n ≤ ρ ^ i * ρ ^ (n - i) := h1.trans h2.le
        _ ≤ ρ ^ i * β := mul_le_mul_of_nonneg_left h5 (zpow_nonneg hρ0.le i)
        _ = β * ρ ^ i := mul_comm _ _
end GroundTheory.PAdicHodge.WittTilt
