-- Prove2me | solution 1 for FiniteEnergyPlane.exists_ball_cylWeight_comparable
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:28:45.357677+00:00
-- url     : https://prove2.me/submissions/cfd8da7a-81de-432e-97e7-e45ab68fbca3

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart



namespace FiniteEnergyPlane

open Metric Filter Topology

namespace KRRG

lemma prod_lo {s : Finset ℂ} {f : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ q ∈ s, a ≤ f q) :
    a ^ s.card ≤ ∏ q ∈ s, f q := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => ha) h

lemma prod_hi {s : Finset ℂ} {f : ℂ → ℝ} {a : ℝ} (h0 : ∀ q ∈ s, 0 ≤ f q)
    (h : ∀ q ∈ s, f q ≤ a) : ∏ q ∈ s, f q ≤ a ^ s.card := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod h0 h

lemma exists_delta (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ (∀ p ∈ Γ₀, ‖p‖ < 1 - 4 * δ) ∧
      ∀ p ∈ Γ₀, ∀ q ∈ Γ₀, p ≠ q → 4 * δ ≤ ‖p - q‖ := by
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 / 8 :=
    nhdsWithin_le_nhds (eventually_le_nhds (by norm_num))
  have t4 : Tendsto (fun δ : ℝ => 4 * δ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => 4 * δ) (𝓝 0) (𝓝 (4 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ Γ₀, ‖p‖ < 1 - 4 * δ := by
    refine (Filter.eventually_all_finset Γ₀).2 fun p hp => ?_
    have hp1 : 0 < 1 - ‖p‖ := by have := mem_ball_zero_iff.1 (hΓ₀ hp); linarith
    exact (t4.eventually (eventually_lt_nhds hp1)).mono fun δ h => by linarith
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ Γ₀, ∀ q ∈ Γ₀, p ≠ q → 4 * δ ≤ ‖p - q‖ := by
    refine (Filter.eventually_all_finset Γ₀).2 fun p _ =>
      (Filter.eventually_all_finset Γ₀).2 fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => absurd hpq h
    · have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
      exact (t4.eventually (eventually_le_nhds hpos)).mono fun _ h _ => h
  obtain ⟨δ, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  exact ⟨δ, h1, h2, h3, h4⟩

end KRRG

open KRRG in
theorem exists_ball_cylWeight_comparable_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      z ∈ ball c r ∧ ball c r ⊆ ball (0 : ℂ) 1 ∧
      ∀ y ∈ ball c r, r ≤ κ * cylWeight Γ₀ y ∧ cylWeight Γ₀ y ≤ κ * r := by
  obtain ⟨δ, hδ, hδ8, hδ1, hδ2⟩ := exists_delta Γ₀ hΓ₀
  set n := Γ₀.card with hn
  have a1 : 0 ≤ ((2 * δ) ^ n)⁻¹ := by positivity
  have a2 : 0 ≤ (3 : ℝ) * 2 ^ n := by positivity
  have a3 : 0 ≤ (δ / 4) / (δ / 2) ^ n := by positivity
  have a4 : 0 ≤ 4 * 2 ^ n / δ := by positivity
  set κ : ℝ := 1 + ((2 * δ) ^ n)⁻¹ + 3 * 2 ^ n + (δ / 4) / (δ / 2) ^ n + 4 * 2 ^ n / δ with hκ
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨κ, by linarith, fun z hz => ?_⟩
  obtain ⟨hz1, hzΓ⟩ := hz
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz1
  have hle2 : ∀ y : ℂ, ‖y‖ < 1 → ∀ q ∈ Γ₀, ‖y - q‖ ≤ 2 := fun y hy q hq =>
    (norm_sub_le _ _).trans (by have := mem_ball_zero_iff.1 (hΓ₀ hq); linarith)
  have hw0 : ∀ y : ℂ, ∀ q ∈ Γ₀, 0 ≤ ‖y - q‖ := fun _ _ _ => norm_nonneg _
  by_cases hnear : ∃ p ∈ Γ₀, ‖z - p‖ < δ
  · obtain ⟨p, hp, hzp⟩ := hnear
    set d := ‖z - p‖ with hd_def
    have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 fun h => hzΓ (by rw [h]; exact hp))
    have hp1 := hδ1 p hp
    have key : ∀ y ∈ ball z (d / 2), d / 2 ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ 3 * d / 2 ∧ ‖y‖ < 1 := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have t1 := norm_sub_le_norm_sub_add_norm_sub z y p
      have t2 := norm_sub_le_norm_sub_add_norm_sub y z p
      have t3 : ‖z - y‖ = ‖y - z‖ := norm_sub_rev _ _
      have t4 : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := norm_le_norm_add_norm_sub' y p
      refine ⟨by linarith, by linarith, by linarith⟩
    refine ⟨z, d / 2, by positivity, mem_ball_self (by positivity),
      fun y hy => mem_ball_zero_iff.2 (key y hy).2.2, fun y hy => ?_⟩
    obtain ⟨k1, k2, k3⟩ := key y hy
    have hw : cylWeight Γ₀ y = ‖y - p‖ * ∏ q ∈ Γ₀.erase p, ‖y - q‖ :=
      (Finset.mul_prod_erase Γ₀ (fun q => ‖y - q‖) hp).symm
    have hPlo : (2 * δ) ^ n ≤ ∏ q ∈ Γ₀.erase p, ‖y - q‖ := by
      calc (2 * δ) ^ n ≤ (2 * δ) ^ (Γ₀.erase p).card :=
            pow_le_pow_of_le_one (by positivity) (by linarith) (Finset.card_erase_le)
        _ ≤ _ := prod_lo (by positivity) fun q hq => by
            have hqp := Finset.ne_of_mem_erase hq
            have hq' := Finset.mem_of_mem_erase hq
            have := hδ2 p hp q hq' (Ne.symm hqp)
            have t1 := norm_sub_le_norm_sub_add_norm_sub p y q
            have t2 : ‖p - y‖ = ‖y - p‖ := norm_sub_rev _ _
            linarith
    have hPhi : ∏ q ∈ Γ₀.erase p, ‖y - q‖ ≤ 2 ^ n := by
      calc ∏ q ∈ Γ₀.erase p, ‖y - q‖ ≤ 2 ^ (Γ₀.erase p).card :=
            prod_hi (fun q _ => norm_nonneg _) fun q hq =>
              hle2 y k3 q (Finset.mem_of_mem_erase hq)
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) Finset.card_erase_le
    have hP0 : 0 ≤ ∏ q ∈ Γ₀.erase p, ‖y - q‖ := Finset.prod_nonneg fun q _ => norm_nonneg _
    rw [hw]
    constructor
    · have hA : d / 2 * (2 * δ) ^ n ≤ ‖y - p‖ * ∏ q ∈ Γ₀.erase p, ‖y - q‖ :=
        mul_le_mul k1 hPlo (by positivity) (norm_nonneg _)
      have hk : ((2 * δ) ^ n)⁻¹ ≤ κ := by linarith
      have hne : (2 * δ) ^ n ≠ 0 := by positivity
      calc d / 2 = ((2 * δ) ^ n)⁻¹ * (d / 2 * (2 * δ) ^ n) := by field_simp
        _ ≤ κ * (‖y - p‖ * ∏ q ∈ Γ₀.erase p, ‖y - q‖) :=
            mul_le_mul hk hA (by positivity) hκ0
    · calc ‖y - p‖ * ∏ q ∈ Γ₀.erase p, ‖y - q‖ ≤ 3 * d / 2 * 2 ^ n :=
            mul_le_mul k2 hPhi hP0 (by positivity)
        _ = 3 * 2 ^ n * (d / 2) := by ring
        _ ≤ κ * (d / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push_neg at hnear
    set r := δ / 4 with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := by linarith
    set c : ℂ := if ‖z‖ ≤ 1 - r then z else (((1 - r) / ‖z‖ : ℝ) : ℂ) * z with hc_def
    have hc : ‖c‖ ≤ 1 - r ∧ ‖z - c‖ < r := by
      by_cases h : ‖z‖ ≤ 1 - r
      · simp only [c, if_pos h]; exact ⟨h, by simpa using hr0⟩
      · simp only [c, if_neg h]
        push_neg at h
        have hz0 : 0 < ‖z‖ := by linarith
        have hq0 : 0 < (1 - r) / ‖z‖ := div_pos (by linarith) hz0
        constructor
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
            div_mul_cancel₀ _ hz0.ne']
        · have e : z - (((1 - r) / ‖z‖ : ℝ) : ℂ) * z = ((1 - (1 - r) / ‖z‖ : ℝ) : ℂ) * z := by
            push_cast; ring
          have hnn : 0 ≤ 1 - (1 - r) / ‖z‖ := by
            rw [sub_nonneg, div_le_one hz0]; linarith
          rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, sub_mul,
            one_mul, div_mul_cancel₀ _ hz0.ne']
          linarith
    have hyz : ∀ y ∈ ball c r, ‖y - z‖ < 2 * r ∧ ‖y‖ < 1 := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have t1 := norm_sub_le_norm_sub_add_norm_sub y c z
      have t2 : ‖c - z‖ = ‖z - c‖ := norm_sub_rev _ _
      have t3 : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := norm_le_norm_add_norm_sub' y c
      exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    refine ⟨c, r, hr0, by rw [mem_ball, dist_eq_norm]; exact hc.2,
      fun y hy => mem_ball_zero_iff.2 (hyz y hy).2, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hyz y hy
    have hq : ∀ q ∈ Γ₀, δ / 2 ≤ ‖y - q‖ := fun q hq => by
      have := hnear q hq
      have t1 := norm_sub_le_norm_sub_add_norm_sub z y q
      have t2 : ‖z - y‖ = ‖y - z‖ := norm_sub_rev _ _
      linarith
    have hlo : (δ / 2) ^ n ≤ cylWeight Γ₀ y := prod_lo (by positivity) hq
    have hhi : cylWeight Γ₀ y ≤ 2 ^ n := prod_hi (fun q _ => norm_nonneg _) (hle2 y h2)
    constructor
    · have hk : (δ / 4) / (δ / 2) ^ n ≤ κ := by linarith
      have hne : (δ / 2) ^ n ≠ 0 := by positivity
      calc r = (δ / 4) / (δ / 2) ^ n * (δ / 2) ^ n := by rw [hr]; field_simp
        _ ≤ κ * cylWeight Γ₀ y := mul_le_mul hk hlo (by positivity) hκ0
    · have hk : 4 * 2 ^ n / δ ≤ κ := by linarith
      calc cylWeight Γ₀ y ≤ 2 ^ n := hhi
        _ = 4 * 2 ^ n / δ * r := by rw [hr]; field_simp
        _ ≤ κ * r := mul_le_mul_of_nonneg_right hk hr0.le

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      z ∈ ball c r ∧ ball c r ⊆ ball (0 : ℂ) 1 ∧
      ∀ y ∈ ball c r, r ≤ κ * cylWeight Γ₀ y ∧ cylWeight Γ₀ y ≤ κ * r :=
  FiniteEnergyPlane.exists_ball_cylWeight_comparable_aux Γ₀ hΓ₀
