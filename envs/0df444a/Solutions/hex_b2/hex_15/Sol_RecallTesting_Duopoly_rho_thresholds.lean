-- Prove2me | solution 1 for RecallTesting.Duopoly.rho_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:44.621197+00:00
-- url     : https://prove2.me/submissions/67e0fc86-f420-428a-935e-126e8f3e8fa7

import Mathlib
import Definitions.hex_13.hex_d2.Def_RecallTesting_Duopoly_Model

open RecallTesting.Duopoly

theorem solution (P : Params) (hS : P.Standing) :
    (rhoST P < P.ρ → 0 < denST P ∧ thetaST P < 1) ∧
    ((0 < discNT P ∧ 0 < thetaNTlo P ∧ thetaNTlo P < thetaNThi P ∧ thetaNThi P < 1) →
      P.ρ < rhoNT P) := by
  rcases hS with ⟨hV, hB, _, _, _, hγ, hγ1, _⟩
  have hq : 0 < 3 * P.V + 4 * P.B := by positivity
  constructor
  · intro hρ
    unfold rhoST at hρ
    have h := (div_lt_iff₀ (by positivity)).mp hρ
    have hgap : 4 * P.B * (P.V + P.B) ^ 2 * (3 + P.γ) ^ 2 < denST P := by
      unfold denST
      linear_combination h
    have hden : 0 < denST P := lt_trans (by positivity) hgap
    exact ⟨hden, (div_lt_one hden).mpr hgap⟩
  · rintro ⟨hD, hlo, _, _⟩
    have h5 : 0 < 5 - P.γ := by linarith only [hγ1]
    unfold thetaNTlo at hlo
    have hnum := (lt_div_iff₀ (by positivity)).mp hlo
    rw [zero_mul] at hnum
    have hb : 0 < bNT P := (Real.sqrt_nonneg _).trans_lt (sub_pos.mp hnum)
    unfold discNT at hD
    have hsq := (div_lt_iff₀ (sq_pos_of_pos hq)).mp (sub_pos.mp hD)
    have hroot : 2 * (P.V + P.B) * (3 + P.γ) * Real.sqrt (P.V * P.B * (5 - P.γ) * P.γ)
        < bNT P * (3 * P.V + 4 * P.B) := by
      apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hb hq).le
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linear_combination hsq
    unfold rhoNT
    apply (lt_div_iff₀ (by positivity)).mpr
    unfold bNT at hroot
    linear_combination hroot
