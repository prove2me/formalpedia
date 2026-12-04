-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.exists_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:47:02.750216+00:00
-- url     : https://prove2.me/submissions/04643167-c514-4649-a840-1e944a2aae50

import Mathlib
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Theorems.hex_e9.hex_77.Thm_GroundTheory_PAdicHodge_WittTilt_exists_approx
import Theorems.hex_6a.hex_16.Thm_GroundTheory_PAdicHodge_WittTilt_gn_sub_le_of_mem
import Theorems.hex_8b.hex_e2.Thm_GroundTheory_PAdicHodge_WittTilt_gn_eq_of_gn_sub_lt
import Theorems.hex_bc.hex_da.Thm_GroundTheory_PAdicHodge_WittTilt_exists_lower_bound
import Theorems.hex_57.hex_35.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_exists_eq_gaussNorm
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_02.hex_72.Thm_GroundTheory_PAdicHodge_WittTilt_convergesAt_toB
import Theorems.hex_68.hex_12.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_lt_one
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
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution {a : ACris K p} (ha : a ≠ 0) :
    ∃ (ρ₂ : ℝ) (N₀ : ℕ) (c₀ : ACrisZero K p), ‖(p : K)‖ < ρ₂ ∧ ρ₂ < 1 ∧
      a - algebraMap _ (ACris K p) c₀ ∈ Ideal.span {(p : ACris K p) ^ N₀} ∧
      (∀ ρ ∈ Set.Icc ‖(p : K)‖ ρ₂, ρ ^ N₀ < gn K p ρ (c₀ : 𝔸)) ∧
      ∀ N ≥ N₀, ∀ c : ACrisZero K p,
        a - algebraMap _ (ACris K p) c ∈ Ideal.span {(p : ACris K p) ^ N} →
          ∀ ρ ∈ Set.Icc ‖(p : K)‖ ρ₂, gn K p ρ (c : 𝔸) = gn K p ρ (c₀ : 𝔸) := by
  set r₀ := ‖(p : K)‖ with hr₀
  have hr0 : 0 < r₀ := norm_p_pos
  have hr1 : r₀ < 1 := norm_p_lt_one
  obtain ⟨B, N₁, hB, hbound⟩ := exists_lower_bound ha
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hB hr1
  set N₀ := max N₁ n
  have hN₀ : r₀ ^ N₀ < B := (pow_le_pow_of_le_one hr0.le hr1.le (le_max_right N₁ n)).trans_lt hn
  obtain ⟨c₀, hc₀⟩ := exists_approx a N₀
  have hlow : r₀ ^ N₀ < gn K p r₀ (c₀ : 𝔸) := hN₀.trans (hbound N₀ (le_max_left _ _) c₀ hc₀)

  have hne : (teichLift K p).coeffB (toB K p (c₀ : 𝔸)) ≠ 0 := by
    intro h
    have h2 : gn K p r₀ (c₀ : 𝔸) = 0 := by unfold gn; rw [h]; simp [gaussNorm]
    linarith [pow_pos hr0 N₀]
  obtain ⟨i, hi⟩ := (convergesAt_toB (K := K) (c₀ : 𝔸) hr0 hr1).exists_eq_gaussNorm hr0 hne
  set β := ‖(teichLift K p).coeffB (toB K p (c₀ : 𝔸)) i‖
  have hf : ContinuousAt (fun ρ : ℝ => β * ρ ^ i - ρ ^ N₀) r₀ :=
    ((continuousAt_const.mul (continuousAt_zpow₀ r₀ i (Or.inl hr0.ne'))).sub
      (continuousAt_id.pow N₀))
  have hf0 : 0 < β * r₀ ^ i - r₀ ^ N₀ := by
    have : β * r₀ ^ i = gn K p r₀ (c₀ : 𝔸) := hi
    linarith
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 (hf.eventually (lt_mem_nhds hf0))
  set ρ₂ := min (r₀ + δ / 2) ((r₀ + 1) / 2)
  have hρ₂a : r₀ < ρ₂ := lt_min (by linarith) (by linarith)
  have hρ₂b : ρ₂ < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hIcc : ∀ ρ ∈ Set.Icc r₀ ρ₂, 0 < ρ ∧ ρ < 1 ∧ r₀ ≤ ρ ∧ ρ ^ N₀ < β * ρ ^ i := by
    intro ρ hρ
    refine ⟨hr0.trans_le hρ.1, hρ.2.trans_lt hρ₂b, hρ.1, ?_⟩
    have hd : dist ρ r₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hρ.1])]
      linarith [hρ.2, min_le_left (r₀ + δ / 2) ((r₀ + 1) / 2)]
    have : 0 < β * ρ ^ i - ρ ^ N₀ := hδf hd
    linarith
  have hgood : ∀ ρ ∈ Set.Icc r₀ ρ₂, ρ ^ N₀ < gn K p ρ (c₀ : 𝔸) := by
    intro ρ hρ
    obtain ⟨h0, h1, -, h2⟩ := hIcc ρ hρ
    exact h2.trans_le ((convergesAt_toB (K := K) (c₀ : 𝔸) h0 h1).le_gaussNorm i)
  refine ⟨ρ₂, N₀, c₀, hρ₂a, hρ₂b, hc₀, hgood, fun N hN c hc ρ hρ => ?_⟩
  obtain ⟨h0, h1, hpρ, -⟩ := hIcc ρ hρ
  have hsub : algebraMap _ (ACris K p) c₀ - algebraMap _ (ACris K p) c ∈
      Ideal.span {(p : ACris K p) ^ N₀} := by
    have hc' : a - algebraMap _ (ACris K p) c ∈ Ideal.span {(p : ACris K p) ^ N₀} :=
      Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hN) hc
    have := sub_mem hc' hc₀
    rwa [sub_sub_sub_cancel_left] at this
  have hle := gn_sub_le_of_mem hpρ h1 hsub
  exact gn_eq_of_gn_sub_lt h0 h1 (hle.trans_lt (hgood ρ hρ))
end GroundTheory.PAdicHodge.WittTilt
