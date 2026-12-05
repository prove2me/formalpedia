-- Prove2me | solution 1 for CheungIBOL.General.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T10:38:57.088838+00:00
-- url     : https://prove2.me/submissions/027c555e-e295-48fe-b2e9-3d39cb8dc2e6

import Definitions.hex_11.hex_11.Def_CheungIBOL_General_Potential

open CheungIBOL.General

theorem solution (b : ℕ+) (N : ℕ) (hN : N ≤ (b : ℕ)) (ε : ℝ) (hε : 0 ≤ ε) :
    (potential ε (((min (b : ℕ) (N + 1) : ℕ) : ℝ) / (b : ℕ)) -
      potential ε ((N : ℝ) / (b : ℕ))) / (1 / (b : ℕ)) +
      (1 + ε) * (1 - potential ε ((N : ℝ) / (b : ℕ))) ≤
    (if N < (b : ℕ) then (1 : ℝ) else 0) *
      (((b : ℕ) + 1 + ε) * (1 - Real.exp (-(1 + ε) / (b : ℕ))) /
        (1 - Real.exp (-(1 + ε)))) := by
  have hBpos : (0 : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast b.pos
  set B : ℝ := ((b : ℕ) : ℝ) with hBdef
  set a : ℝ := 1 + ε with ha
  have hapos : 0 < a := by linarith
  have hE1 : 1 < Real.exp a := by simpa using Real.exp_lt_exp.mpr hapos
  rcases lt_or_eq_of_le hN with hlt | heq
  · rw [if_pos hlt, one_mul, min_eq_right (by omega : N + 1 ≤ (b : ℕ))]
    have hNB : (N : ℝ) + 1 ≤ B := by
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at h1; exact h1
    unfold potential
    set u := Real.exp (a * ((N : ℝ) / B)) with hu
    set v := Real.exp (a / B) with hv
    set E := Real.exp a with hE
    have hupos : 0 < u := Real.exp_pos _
    have hvpos : 0 < v := Real.exp_pos _
    have hw : Real.exp (a * (((N + 1 : ℕ) : ℝ) / B)) = u * v := by
      rw [hu, hv, ← Real.exp_add]; congr 1; push_cast; field_simp
    have hwE : u * v ≤ E := by
      rw [← hw]; apply Real.exp_le_exp.mpr
      have : ((N + 1 : ℕ) : ℝ) / B ≤ 1 := by
        rw [div_le_one hBpos]; push_cast; exact hNB
      nlinarith
    have hcoef : a ≤ B * (v - 1) := by
      have := Real.add_one_le_exp (a / B)
      rw [← hv] at this
      have : a / B ≤ v - 1 := by linarith
      rwa [div_le_iff₀ hBpos, mul_comm] at this
    have hinv : Real.exp (-a / B) = v⁻¹ := by
      rw [hv, ← Real.exp_neg]; ring_nf
    have hinvE : Real.exp (-a) = E⁻¹ := by rw [hE, Real.exp_neg]
    rw [hw, hinv, hinvE]
    have hD : 0 < E - 1 := by linarith
    have hE0 : 0 < E := by linarith
    have hL : ((u * v - 1) / (E - 1) - (u - 1) / (E - 1)) / (1 / B) + a * (1 - (u - 1) / (E - 1))
        = (B * u * (v - 1) + a * (E - u)) / (E - 1) := by
      field_simp; ring
    have hR : (B + 1 + ε) * (1 - v⁻¹) / (1 - E⁻¹) = (B + a) * (v - 1) * E / (v * (E - 1)) := by
      rw [ha]; field_simp; ring
    rw [hL, hR, div_le_div_iff₀ hD (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hwE) (sub_nonneg.mpr hcoef)]
  · subst heq
    rw [if_neg (lt_irrefl _), zero_mul, min_eq_left (by omega)]
    unfold potential
    have : ((b : ℕ) : ℝ) / B = 1 := div_self hBpos.ne'
    rw [this, mul_one, sub_self, zero_div, div_self (by linarith), sub_self, mul_zero, add_zero]
