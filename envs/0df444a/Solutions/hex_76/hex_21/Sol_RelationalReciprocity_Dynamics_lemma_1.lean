-- Prove2me | solution 1 for RelationalReciprocity.Dynamics.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:56:13.337627+00:00
-- url     : https://prove2.me/submissions/34817f11-e4d5-4e7b-a162-d7fc7343a31a

import Mathlib
import Definitions.hex_01.hex_ad.Def_RelationalReciprocity_Dynamics_Model

open RelationalReciprocity.Dynamics

lemma rr_bonus_factor (P : Params) (e w : ℝ) (h : 0 ≤ P.η * w * P.θ) :
    bonus P e w = (e - Real.sqrt (P.η * w * P.θ)) ^ 2 *
      (e + 2 * Real.sqrt (P.η * w * P.θ)) / 3 := by
  have hs := Real.sq_sqrt h
  unfold bonus
  linear_combination e * hs

lemma rr_bonus_nonpos (P : Params) (e w : ℝ) (he : 0 ≤ e) (h : 0 ≤ P.η * w * P.θ)
    (hb : bonus P e w ≤ 0) : e = Real.sqrt (P.η * w * P.θ) := by
  rw [rr_bonus_factor P e w h] at hb
  set s := Real.sqrt (P.η * w * P.θ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le (add_nonneg he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs)) with h0 | h0
  · linarith
  · have : (e - s) ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hc h0
      linarith
    nlinarith [sq_nonneg (e - s)]

theorem solution (P : RelationalReciprocity.Dynamics.Params)
    (hP : P.Standing) (hη : 0 < P.η) :
    (∀ e w : ℝ, RelationalReciprocity.Dynamics.IsOptimal P 0 e w ↔
        w = P.η * P.θ ^ 3 / 4 ∧ e = P.η * P.θ ^ 2 / 2) ∧
    RelationalReciprocity.Dynamics.bonus P (P.η * P.θ ^ 2 / 2) (P.η * P.θ ^ 3 / 4) = 0 ∧
    RelationalReciprocity.Dynamics.profit P (P.η * P.θ ^ 2 / 2) (P.η * P.θ ^ 3 / 4) =
      P.η * P.θ ^ 3 / 4 ∧
    RelationalReciprocity.Dynamics.agentUtility P (P.η * P.θ ^ 2 / 2) (P.η * P.θ ^ 3 / 4) 0 =
      P.η * P.θ ^ 3 / 4 + P.η ^ 3 * P.θ ^ 6 / 12 := by
  have hθ : 0 < P.θ := hP.1
  have hηθ : 0 < P.η * P.θ := mul_pos hη hθ
  have hsq0 : Real.sqrt (P.η * (P.η * P.θ ^ 3 / 4) * P.θ) = P.η * P.θ ^ 2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    ring
  have hb0 : bonus P (P.η * P.θ ^ 2 / 2) (P.η * P.θ ^ 3 / 4) = 0 := by
    rw [rr_bonus_factor P _ _ (by positivity), hsq0]
    ring
  refine ⟨?_, hb0, ?_, ?_⟩
  · intro e w
    constructor
    · rintro ⟨⟨he, hw, hb⟩, hopt⟩
      simp only at he hw hb
      have hnn : 0 ≤ P.η * w * P.θ := by positivity
      have hes := rr_bonus_nonpos P e w he hnn hb
      have hss := Real.sq_sqrt hnn
      have hbe : bonus P e w = 0 := by
        rw [rr_bonus_factor P e w hnn, ← hes]; ring
      set s := Real.sqrt (P.η * w * P.θ)
      have hopt' := hopt (P.η * P.θ ^ 2 / 2, P.η * P.θ ^ 3 / 4)
        ⟨by simp only; positivity, by simp only; positivity, by simp only; rw [hb0]⟩
      simp only [profit] at hopt'
      rw [hb0, hbe] at hopt'
      -- ηθ (sθ - w) - η²θ⁴/4 = -(s - ηθ²/2)²
      have key : (s - P.η * P.θ ^ 2 / 2) ^ 2 ≤ 0 := by
        have h1 : P.η * P.θ * (P.η * P.θ ^ 2 / 2 * P.θ - 0 - P.η * P.θ ^ 3 / 4)
            ≤ P.η * P.θ * (e * P.θ - 0 - w) := mul_le_mul_of_nonneg_left hopt' hηθ.le
        rw [hes] at h1
        nlinarith
      have hs2 : s = P.η * P.θ ^ 2 / 2 := by nlinarith [sq_nonneg (s - P.η * P.θ ^ 2 / 2)]
      refine ⟨?_, by rw [hes, hs2]⟩
      have : P.η * P.θ * w = P.η * P.θ * (P.η * P.θ ^ 3 / 4) := by
        rw [hs2] at hss; nlinarith
      exact mul_left_cancel₀ hηθ.ne' this
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨by simp only; positivity, by simp only; positivity, by simp only; rw [hb0]⟩, ?_⟩
      rintro ⟨x1, x2⟩ ⟨hx1, hx2, hxb⟩
      simp only at hx1 hx2 hxb ⊢
      have hnn : 0 ≤ P.η * x2 * P.θ := by positivity
      have hes := rr_bonus_nonpos P x1 x2 hx1 hnn hxb
      have hss := Real.sq_sqrt hnn
      have hbe : bonus P x1 x2 = 0 := by
        rw [rr_bonus_factor P x1 x2 hnn, ← hes]; ring
      simp only [profit]
      rw [hb0, hbe, hes]
      set s := Real.sqrt (P.η * x2 * P.θ)
      have h2 : P.η * P.θ * (s * P.θ - 0 - x2) ≤
          P.η * P.θ * (P.η * P.θ ^ 2 / 2 * P.θ - 0 - P.η * P.θ ^ 3 / 4) := by
        nlinarith [sq_nonneg (s - P.η * P.θ ^ 2 / 2)]
      exact le_of_mul_le_mul_left h2 hηθ
  · simp only [profit]; rw [hb0]; ring
  · simp only [agentUtility]; ring
