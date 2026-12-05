-- Prove2me | solution 1 for BrandLicensing.Intensive.eq_F2_intensive_margin
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:12:13.139953+00:00
-- url     : https://prove2.me/submissions/44eb92a4-64b9-462f-b61f-fec978d1bfc2

import Mathlib
import Definitions.hex_a1.hex_3c.Def_BrandLicensing_Intensive_Model

open BrandLicensing.Intensive

lemma bl_F2_Xi_pos (P : Params) (hP : P.Standing) : 0 < Xi P := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  unfold Xi
  have h1 : (1 - P.α) ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 - P.α) ^ 2 * P.ρ ≤ P.ρ := by nlinarith
  nlinarith

lemma bl_F2_D_pos (P : Params) (hP : P.Standing) : 0 < Dlic P := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  unfold Dlic
  have h1 : 3 - (2 - P.α) * P.α ≤ 3 := by nlinarith
  nlinarith

lemma bl_F2_num_neg (P : Params) (hP : P.Standing) (hρ : 0 < P.ρ) : thetaI_num P < 0 := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  unfold thetaI_num
  have hb0 : 0 ≤ (2 - P.α) * P.α := by nlinarith
  have hlr1 : P.lam * P.ρ ≤ P.lam := by nlinarith
  have hlr2 : P.lam * P.ρ ≤ P.ρ := by nlinarith
  have hA : 2 * P.lam * P.ρ * ((5 - 3 * (2 - P.α) * P.α) * P.lam - 4)
      ≤ 2 * P.lam * P.ρ * (5 * P.lam - 4) := by
    have : 0 ≤ 2 * P.lam * P.ρ * (3 * (2 - P.α) * P.α * P.lam) := by
      have : 0 ≤ 3 * (2 - P.α) * P.α * P.lam := by nlinarith
      have : 0 ≤ 2 * P.lam * P.ρ := by positivity
      positivity
    nlinarith
  have hsq : 0 ≤ P.ρ ^ 2 * ((2 - (2 - P.α) * P.α) * P.lam - 1) ^ 2 := by positivity
  rcases eq_or_lt_of_le hl0 with h0 | h0
  · rw [← h0]; nlinarith
  · have : 0 < P.lam * (8 * P.ρ + 8 * P.lam - 10 * P.lam * P.ρ) := by
      apply mul_pos h0; nlinarith
    nlinarith

theorem solution (P : Params) (hP : P.Standing) :
    piH_cf P - piL_cf P =
      P.μ ^ 2 * (1 - P.α) ^ 2 * (P.θ * thetaI_den P - thetaI_num P) / (2 * Xi P * Dlic P) ∧
    (0 < P.ρ → P.α < 1 →
      (piH_cf P = piL_cf P ↔ thetaI_den P ≠ 0 ∧ P.θ = thetaI P)) := by
  have hX := bl_F2_Xi_pos P hP
  have hD := bl_F2_D_pos P hP
  have hid : piH_cf P - piL_cf P =
      P.μ ^ 2 * (1 - P.α) ^ 2 * (P.θ * thetaI_den P - thetaI_num P) / (2 * Xi P * Dlic P) := by
    have hX' := hX.ne'
    have hD' := hD.ne'
    have hD2 : 4 - P.ρ * (3 - P.α * (2 - P.α)) ≠ 0 := by
      intro h; apply hD'; unfold Dlic; linarith [h]
    unfold piH_cf piL_cf thetaI_num thetaI_den
    field_simp
    unfold Xi Dlic
    ring
  refine ⟨hid, fun hρ hα => ?_⟩
  have hμ : 0 < P.μ := hP.2.2.2.1
  have hc : 0 < P.μ ^ 2 * (1 - P.α) ^ 2 := by
    have : 0 < 1 - P.α := by linarith
    positivity
  have hnum := bl_F2_num_neg P hP hρ
  rw [← sub_eq_zero, hid, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hc.ne'
    · have hden : thetaI_den P ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h; linarith
      exact ⟨hden, by rw [thetaI, eq_div_iff hden]; exact h⟩
    · exfalso; have : 0 < 2 * Xi P * Dlic P := by positivity
      linarith
  · rintro ⟨hden, hθ⟩
    left; right
    rw [hθ, thetaI, div_mul_cancel₀ _ hden]
