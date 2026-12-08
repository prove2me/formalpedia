-- Prove2me | solution 2 for Noba2018.Periodic.Bridges.exponentialSquareTail
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:21:59.352128+00:00
-- url     : https://prove2.me/submissions/c7a9c5a9-b433-4b96-b8e2-1b08c90255f5

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem solution (s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    ∃ C > 0, ∀ z : ℝ, d ≤ |z| →
      1 + Real.exp (s * z) ≤ C * (Real.exp (s * z) - 1) ^ 2 := by
  have hsd : 0 < s * d := mul_pos hs hd
  set a : ℝ := Real.exp (s * d) with ha_def
  set b : ℝ := Real.exp (-(s * d)) with hb_def
  have ha1 : 1 < a := by
    rw [ha_def, Real.one_lt_exp_iff]
    exact hsd
  have ha0 : 0 < a := lt_trans one_pos ha1
  have hb0 : 0 < b := Real.exp_pos _
  have hb1 : b < 1 := by
    rw [hb_def, Real.exp_lt_one_iff]
    linarith
  -- Constants for the two tails.
  set C₁ : ℝ := (a + 1) / (a - 1) ^ 2 with hC₁_def
  set C₂ : ℝ := 2 / (1 - b) ^ 2 with hC₂_def
  have hC₁ : 0 < C₁ := by
    rw [hC₁_def]
    apply div_pos (by linarith) (pow_pos (by linarith) _)
  have hC₂ : 0 < C₂ := by
    rw [hC₂_def]
    apply div_pos (by norm_num) (pow_pos (by linarith) _)
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro z hz
  have hz' : d ≤ z ∨ d ≤ -z := le_abs.mp hz
  set x : ℝ := Real.exp (s * z) with hx_def
  have hx0 : 0 < x := Real.exp_pos _
  rcases hz' with hzpos | hzneg
  · -- Right tail: z ≥ d, so x ≥ a > 1.
    have hax : a ≤ x := by
      rw [ha_def, hx_def]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hzpos hs.le
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    have hkey : (1 + x) * (a - 1) ^ 2 ≤ (a + 1) * (x - 1) ^ 2 := by
      have h1 : (a + 1) * (x - 1) - (1 + x) * (a - 1) = 2 * (x - a) := by ring
      have h2 : (1 + x) * (a - 1) ≤ (a + 1) * (x - 1) := by linarith [h1, hax]
      have h3 : (a - 1) ^ 2 ≤ (a - 1) * (x - 1) := by
        have h : (0:ℝ) ≤ a - 1 := by linarith
        have h' : a - 1 ≤ x - 1 := by linarith
        calc (a - 1) ^ 2 = (a - 1) * (a - 1) := by ring
          _ ≤ (a - 1) * (x - 1) := mul_le_mul_of_nonneg_left h' h
      calc (1 + x) * (a - 1) ^ 2 ≤ (1 + x) * ((a - 1) * (x - 1)) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = ((1 + x) * (a - 1)) * (x - 1) := by ring
        _ ≤ ((a + 1) * (x - 1)) * (x - 1) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = (a + 1) * (x - 1) ^ 2 := by ring
    have hbound : 1 + x ≤ C₁ * (x - 1) ^ 2 := by
      rw [hC₁_def]
      rw [show (a + 1) / (a - 1) ^ 2 * (x - 1) ^ 2
          = ((a + 1) * (x - 1) ^ 2) / (a - 1) ^ 2 by ring]
      rw [le_div_iff₀ (pow_pos (show (0:ℝ) < a - 1 by linarith) _)]
      exact hkey
    calc 1 + x ≤ C₁ * (x - 1) ^ 2 := hbound
      _ ≤ max C₁ C₂ * (x - 1) ^ 2 := mul_le_mul_of_nonneg_right hC hsq
  · -- Left tail: z ≤ -d, so 0 < x ≤ b < 1.
    have hsdneg : s * z ≤ -(s * d) := by
      have : s * z ≤ s * (-d) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have heq : s * (-d) = -(s * d) := by ring
      linarith [this, heq.le]
    have hxb : x ≤ b := by
      rw [hx_def, hb_def]
      exact Real.exp_le_exp.mpr hsdneg
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    have hkey : (1 + x) * (1 - b) ^ 2 ≤ 2 * (x - 1) ^ 2 := by
      have hsqle : (1 - b) ^ 2 ≤ (x - 1) ^ 2 := by
        have h1 : (0:ℝ) ≤ 1 - b := by linarith
        have h2 : 1 - b ≤ 1 - x := by linarith
        have h3 : (1 - b) ^ 2 ≤ (1 - x) ^ 2 := by
          calc (1 - b) ^ 2 = (1 - b) * (1 - b) := by ring
            _ ≤ (1 - x) * (1 - x) :=
                mul_le_mul h2 h2 h1 (by linarith)
            _ = (1 - x) ^ 2 := by ring
        have heq : (1 - x) ^ 2 = (x - 1) ^ 2 := by ring
        linarith [h3, heq.le, heq.ge]
      calc (1 + x) * (1 - b) ^ 2 ≤ 2 * (1 - b) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            linarith
        _ ≤ 2 * (x - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsqle (by norm_num)
    have hbound : 1 + x ≤ C₂ * (x - 1) ^ 2 := by
      rw [hC₂_def]
      rw [show (2 : ℝ) / (1 - b) ^ 2 * (x - 1) ^ 2
          = (2 * (x - 1) ^ 2) / (1 - b) ^ 2 by ring]
      rw [le_div_iff₀ (pow_pos (show (0:ℝ) < 1 - b by linarith) _)]
      exact hkey
    calc 1 + x ≤ C₂ * (x - 1) ^ 2 := hbound
      _ ≤ max C₁ C₂ * (x - 1) ^ 2 := mul_le_mul_of_nonneg_right hC hsq
