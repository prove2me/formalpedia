-- Prove2me | solution 1 for BrandLicensing.Intensive.eq_F6_extension_effort_gap
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:14:17.814963+00:00
-- url     : https://prove2.me/submissions/b3d597cb-8fc6-4fc4-97fc-e1eacca3fd7d

import Mathlib
import Definitions.hex_a1.hex_3c.Def_BrandLicensing_Intensive_Model

open BrandLicensing.Intensive

lemma bl_F6_Xi_pos (P : Params) (hP : P.Standing) : 0 < Xi P := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  unfold Xi
  have h1 : (1 - P.α) ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 - P.α) ^ 2 * P.ρ ≤ P.ρ := by nlinarith
  nlinarith

lemma bl_F6_D_pos (P : Params) (hP : P.Standing) : 0 < Dlic P := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  unfold Dlic
  have h1 : 3 - (2 - P.α) * P.α ≤ 3 := by nlinarith
  nlinarith

lemma bl_F6_K_pos (P : Params) (hP : P.Standing) (hρ : 0 < P.ρ) :
    0 < P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) + P.ρ := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  have h1 : (1 - P.α) ^ 2 ≤ 1 := by nlinarith
  have h2 : 0 ≤ 2 - (1 - P.α) ^ 2 * P.ρ := by nlinarith
  have : 0 ≤ P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) := mul_nonneg hl0 h2
  linarith

lemma bl_F6_g_pos (P : Params) (hP : P.Standing) (hρ : 0 < P.ρ) (hα : P.α < 1) :
    0 < 2 - P.ρ - P.lam * (2 - (2 - (2 - P.α) * P.α) * P.ρ) := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, he⟩ := hP
  have hg : 2 - P.ρ - P.lam * (2 - (2 - (2 - P.α) * P.α) * P.ρ)
      = (2 - P.ρ) * (1 - P.lam) + P.lam * ((1 - P.α) ^ 2 * P.ρ) := by ring
  rw [hg]
  have h3 : 0 < (1 - P.α) ^ 2 * P.ρ := by
    have : 0 < 1 - P.α := by linarith
    positivity
  rcases eq_or_lt_of_le hl1 with h | h
  · rw [h]; nlinarith
  · have : 0 < (2 - P.ρ) * (1 - P.lam) := mul_pos (by linarith) (by linarith)
    nlinarith

theorem solution (P : Params) (hP : P.Standing) :
    eEH_cf P - eEL_cf P =
      (1 - P.α) * P.μ
        * ((P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) + P.ρ) / Xi P - (1 + P.lam) * P.ρ / Dlic P) ∧
    (0 < P.ρ → P.α < 1 → thetaI_den P ≠ 0 → P.θ = thetaI P →
      eEH_cf P - eEL_cf P =
        -((1 - P.α) * P.μ * P.ρ * (2 - P.ρ - P.lam * (2 - (2 - (2 - P.α) * P.α) * P.ρ))
          / (Dlic P * (P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) + P.ρ))) ∧
      eEH_cf P - eEL_cf P < 0) := by
  have hX := bl_F6_Xi_pos P hP
  have hD := bl_F6_D_pos P hP
  have hX' := hX.ne'
  have hD' := hD.ne'
  have hid : eEH_cf P - eEL_cf P =
      (1 - P.α) * P.μ
        * ((P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) + P.ρ) / Xi P - (1 + P.lam) * P.ρ / Dlic P) := by
    unfold eEH_cf eEL_cf
    field_simp
    ring
  have hfrac : eEH_cf P - eEL_cf P =
      (1 - P.α) * P.μ * ((P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) + P.ρ) * Dlic P
        - (1 + P.lam) * P.ρ * Xi P) / (Xi P * Dlic P) := by
    rw [hid]; field_simp
  refine ⟨hid, fun hρ hα hden hθ => ?_⟩
  have hK := bl_F6_K_pos P hP hρ
  have hg := bl_F6_g_pos P hP hρ hα
  have hθ' : P.θ * thetaI_den P = thetaI_num P := by
    rw [hθ, thetaI, div_mul_cancel₀ _ hden]
  have h2 : eEH_cf P - eEL_cf P =
      -((1 - P.α) * P.μ * P.ρ * (2 - P.ρ - P.lam * (2 - (2 - (2 - P.α) * P.α) * P.ρ))
          / (Dlic P * (P.lam * (2 - (1 - P.α) ^ 2 * P.ρ) + P.ρ))) := by
    rw [hfrac, ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    unfold thetaI_num thetaI_den at hθ'
    unfold Dlic Xi
    linear_combination
      ((4 - (3 - (2 - P.α) * P.α) * P.ρ)
        * (P.μ * (P.α - 1) * (P.α ^ 2 * P.ρ - 2 * P.α * P.ρ + P.ρ - 2))) * hθ'
  have hμ : 0 < P.μ := hP.2.2.2.1
  have hb : 0 < 1 - P.α := by linarith
  refine ⟨h2, ?_⟩
  rw [h2, neg_lt_zero]
  positivity
