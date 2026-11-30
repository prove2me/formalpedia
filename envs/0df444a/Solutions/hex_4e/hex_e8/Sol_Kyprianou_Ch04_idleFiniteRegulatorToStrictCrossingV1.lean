-- Prove2me | solution 1 for Kyprianou.Ch04.idleFiniteRegulatorToStrictCrossingV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T13:00:34.920651+00:00
-- url     : https://prove2.me/submissions/0f3756eb-abd6-443e-b761-446d293a718c

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (f : NNReal → Real) (d w : Real) (hd : 0 < d)
    (hbdd : ∀ t : NNReal, BddAbove (f '' Iic t))
    (J : Nat → ENNReal)
    (hJ : ∀ n : Nat,
      ENNReal.ofReal (max w (sSup (f '' Iic (n : NNReal))) - w) =
        ENNReal.ofReal d * J n) :
    ∀ x : Real, 0 ≤ x →
      (ENNReal.ofReal x < (⨆ n : Nat, J n) ↔
        ∃ t : NNReal, w + d * x < f t) := by
  intro x hx
  have hd0 : ENNReal.ofReal d ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hd]
  have hdtop : ENNReal.ofReal d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hJn : ∀ n, J n = ENNReal.ofReal ((max w (sSup (f '' Iic (n : NNReal))) - w) / d) := by
    intro n
    have h := hJ n
    have hcalc : J n = (ENNReal.ofReal d)⁻¹ *
        ENNReal.ofReal (max w (sSup (f '' Iic (n : NNReal))) - w) := by
      rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hd0 hdtop, one_mul]
    rw [hcalc, ← ENNReal.ofReal_inv_of_pos hd,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    congr 1
    exact mul_comm _ _
  have hmax : ∀ a b : ℝ, max a b - a = max 0 (b - a) := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  constructor
  · intro hlt
    simp only [hJn] at hlt
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx] at hn
    rw [hmax w (sSup (f '' Iic (n : NNReal)))] at hn
    have hdx : (0 : ℝ) ≤ x * d := mul_nonneg hx hd.le
    have hS : w + d * x < sSup (f '' Iic (n : NNReal)) := by
      rw [lt_div_iff₀ hd] at hn
      rcases lt_max_iff.mp hn with h | h
      · linarith
      · linarith
    obtain ⟨y, hy, hlt'⟩ := (lt_csSup_iff (hbdd n) (Set.nonempty_Iic.image f)).mp hS
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, hlt'⟩
  · rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have htI : t ∈ Iic (n : NNReal) := hn
    have hS : w + d * x < sSup (f '' Iic (n : NNReal)) :=
      lt_of_lt_of_le ht (le_csSup (hbdd n) ⟨t, htI, rfl⟩)
    have hS' : (0 : ℝ) < sSup (f '' Iic (n : NNReal)) - w := by
      have hdx : (0 : ℝ) ≤ d * x := mul_nonneg hd.le hx
      linarith
    have hx' : x < (max w (sSup (f '' Iic (n : NNReal))) - w) / d := by
      rw [hmax w (sSup (f '' Iic (n : NNReal))), max_eq_right hS'.le, lt_div_iff₀ hd]
      linarith
    have hlt : ENNReal.ofReal x < J n := by
      rw [hJn n, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx]
      exact hx'
    exact lt_of_lt_of_le hlt (le_iSup J n)
