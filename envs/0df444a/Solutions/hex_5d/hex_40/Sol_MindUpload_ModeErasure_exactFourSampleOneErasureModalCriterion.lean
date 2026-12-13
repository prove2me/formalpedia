-- Prove2me | solution 1 for MindUpload.ModeErasure.exactFourSampleOneErasureModalCriterion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:15:27.153765+00:00
-- url     : https://prove2.me/submissions/c05ec571-d107-421c-95ca-37bc245c88c7

import Mathlib.Data.Real.Basic
import Mathlib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


def uniqueAmplitudes (p q : ℝ) (i j k : ℕ) : Prop :=
  ∀ a b c : ℝ,
    a + b*p^i + c*q^i = 0 →
    a + b*p^j + c*q^j = 0 →
    a + b*p^k + c*q^k = 0 →
    a = 0 ∧ b = 0 ∧ c = 0

theorem solution (p q : ℝ) :
    (uniqueAmplitudes p q 0 1 2 ∧ uniqueAmplitudes p q 0 1 3 ∧
     uniqueAmplitudes p q 0 2 3 ∧ uniqueAmplitudes p q 1 2 3) ↔
    (p-1)*(q-1)*(q-p)*p*q*(1+p+q)*(p+q+p*q) ≠ 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hp1 : p - 1 ≠ 0 := by
      intro h; obtain rfl : p = 1 := by linarith
      have := (h1 1 (-1) 0 (by simp) (by simp) (by simp)).2.1; norm_num at this
    have hq1 : q - 1 ≠ 0 := by
      intro h; obtain rfl : q = 1 := by linarith
      have := (h1 1 0 (-1) (by simp) (by simp) (by simp)).2.2; norm_num at this
    have hqp : q - p ≠ 0 := by
      intro h; obtain rfl : q = p := by linarith
      have := (h1 0 1 (-1) (by simp) (by ring) (by ring)).2.1; norm_num at this
    have hp0 : p ≠ 0 := by
      intro h; subst h; have := (h4 0 1 0 (by simp) (by simp) (by simp)).2.1; norm_num at this
    have hq0 : q ≠ 0 := by
      intro h; subst h; have := (h4 0 0 1 (by simp) (by simp) (by simp)).2.2; norm_num at this
    have h6 : 1 + p + q ≠ 0 := by
      intro h
      have := (h2 (q - p) (1 - q) (p - 1) (by ring) (by ring)
        (by linear_combination (p - 1) * (q - 1) * (q - p) * h)).2.2
      exact hp1 this
    have h7 : p + q + p * q ≠ 0 := by
      intro h
      have := (h3 (q^2 - p^2) (1 - q^2) (p^2 - 1) (by ring) (by ring)
        (by linear_combination (p - 1) * (q - 1) * (q - p) * h)).2.2
      have hm : (p - 1) * (p + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.mp hm with hm | hm
      · exact hp1 hm
      · have : p = -1 := by linarith
        subst this; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hq1) hqp) hp0) hq0) h6) h7
  · intro hD
    have hp1 : p - 1 ≠ 0 := fun h => hD (by rw [h]; ring)
    have hq1 : q - 1 ≠ 0 := fun h => hD (by rw [h]; ring)
    have hqp : q - p ≠ 0 := fun h => hD (by rw [h]; ring)
    have hp0 : p ≠ 0 := fun h => hD (by rw [h]; ring)
    have hq0 : q ≠ 0 := fun h => hD (by rw [h]; ring)
    have h6 : 1 + p + q ≠ 0 := fun h => hD (by rw [h]; ring)
    have h7 : p + q + p * q ≠ 0 := fun h => hD (by rw [h]; ring)
    have U012 : ((p-1)*(q-1)*(q-p)) ≠ 0 → uniqueAmplitudes p q 0 1 2 := by
      intro hD a b c e1 e2 e3
      refine ⟨?_, ?_, ?_⟩
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)) * a = 0)).resolve_left hD
        linear_combination (-p^2*q + p*q^2) * e1 + (p^2 - q^2) * e2 + (-p + q) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)) * b = 0)).resolve_left hD
        linear_combination (-q^2 + q) * e1 + (q^2 - 1) * e2 + (1 - q) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)) * c = 0)).resolve_left hD
        linear_combination (p^2 - p) * e1 + (1 - p^2) * e2 + (p - 1) * e3
    have U013 : ((p-1)*(q-1)*(q-p)*(1+p+q)) ≠ 0 → uniqueAmplitudes p q 0 1 3 := by
      intro hD a b c e1 e2 e3
      refine ⟨?_, ?_, ?_⟩
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*(1+p+q)) * a = 0)).resolve_left hD
        linear_combination (-p^3*q + p*q^3) * e1 + (p^3 - q^3) * e2 + (-p + q) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*(1+p+q)) * b = 0)).resolve_left hD
        linear_combination (-q^3 + q) * e1 + (q^3 - 1) * e2 + (1 - q) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*(1+p+q)) * c = 0)).resolve_left hD
        linear_combination (p^3 - p) * e1 + (1 - p^3) * e2 + (p - 1) * e3
    have U023 : ((p-1)*(q-1)*(q-p)*(p+q+p*q)) ≠ 0 → uniqueAmplitudes p q 0 2 3 := by
      intro hD a b c e1 e2 e3
      refine ⟨?_, ?_, ?_⟩
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*(p+q+p*q)) * a = 0)).resolve_left hD
        linear_combination (-p^3*q^2 + p^2*q^3) * e1 + (p^3 - q^3) * e2 + (-p^2 + q^2) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*(p+q+p*q)) * b = 0)).resolve_left hD
        linear_combination (-q^3 + q^2) * e1 + (q^3 - 1) * e2 + (1 - q^2) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*(p+q+p*q)) * c = 0)).resolve_left hD
        linear_combination (p^3 - p^2) * e1 + (1 - p^3) * e2 + (p^2 - 1) * e3
    have U123 : ((p-1)*(q-1)*(q-p)*p*q) ≠ 0 → uniqueAmplitudes p q 1 2 3 := by
      intro hD a b c e1 e2 e3
      refine ⟨?_, ?_, ?_⟩
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*p*q) * a = 0)).resolve_left hD
        linear_combination (-p^3*q^2 + p^2*q^3) * e1 + (p^3*q - p*q^3) * e2 + (-p^2*q + p*q^2) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*p*q) * b = 0)).resolve_left hD
        linear_combination (-q^3 + q^2) * e1 + (q^3 - q) * e2 + (-q^2 + q) * e3
      · apply (mul_eq_zero.mp (?_ : ((p-1)*(q-1)*(q-p)*p*q) * c = 0)).resolve_left hD
        linear_combination (p^3 - p^2) * e1 + (-p^3 + p) * e2 + (p^2 - p) * e3
    exact ⟨U012 (by simp_all), U013 (by simp_all), U023 (by simp_all), U123 (by simp_all)⟩


