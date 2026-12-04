-- Prove2me | solution 1 for FowlerLSQC.Shor.measurementProb_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:25:06.13448+00:00
-- url     : https://prove2.me/submissions/72ed6d81-95a4-4c1c-a3f0-7be31b8a4edb

import Mathlib
import Definitions.hex_93.hex_c4.Def_FowlerLSQC_Shor_measurementProb

namespace SHORAux

open FowlerLSQC.Shor

lemma term_eq (j p r M L : ℕ) (hM : 2 ^ (2 * L) = r * M) (hr0 : r ≠ 0) (hM0 : M ≠ 0) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j * p * r : ℕ) : ℂ) / (2 : ℂ) ^ (2 * L)) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (M : ℂ))) ^ p := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have h2 : ((2 : ℂ)) ^ (2 * L) = (r : ℂ) * M := by exact_mod_cast hM
  rw [h2]
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  push_cast
  field_simp

lemma zpow_M (j M : ℕ) (hM0 : M ≠ 0) :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (M : ℂ))) ^ M = 1 := by
  rw [← Complex.exp_nat_mul]
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  have : (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (M : ℂ)) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [this]
  exact Complex.exp_nat_mul_two_pi_mul_I j

end SHORAux

open FowlerLSQC.Shor

theorem solution (r L : ℕ) (hr : r ∣ 2 ^ (2 * L)) :
    (∀ c : ℕ, c < r → measurementProb (c * (2 ^ (2 * L) / r)) r L = 1 / (r : ℝ)) ∧
    (∀ j : ℕ, j < 2 ^ (2 * L) → (∀ c : ℕ, c < r → j ≠ c * (2 ^ (2 * L) / r)) →
      measurementProb j r L = 0) := by
  obtain ⟨M, hM⟩ := hr
  have hNpos : 0 < 2 ^ (2 * L) := by positivity
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul] at hM; omega
  have hM0 : M ≠ 0 := by rintro rfl; rw [mul_zero] at hM; omega
  have hdiv : 2 ^ (2 * L) / r = M := by rw [hM, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr0)]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro c hc
    unfold measurementProb
    rw [hdiv]
    simp_rw [SHORAux.term_eq _ _ r M L hM hr0 hM0]
    have hz : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c * M : ℕ) : ℂ) / (M : ℂ)) = 1 := by
      have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      have : 2 * (Real.pi : ℂ) * Complex.I * ((c * M : ℕ) : ℂ) / (M : ℂ) = (c : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [this]; exact Complex.exp_nat_mul_two_pi_mul_I c
    rw [hz]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2 : ((2 : ℂ)) ^ (2 * L) = (r : ℂ) * M := by exact_mod_cast hM
    rw [h2]
    have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
    have e : ((Real.sqrt r : ℂ) / ((r : ℂ) * M)) * (M : ℂ) = ((Real.sqrt r / r : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt hrR.le]
    field_simp
  · intro j hj hne
    unfold measurementProb
    rw [hdiv]
    simp_rw [SHORAux.term_eq _ _ r M L hM hr0 hM0]
    set z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (M : ℂ)) with hzdef
    have hz1 : z ≠ 1 := by
      intro h1
      rw [hzdef, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      have hjn : (j : ℂ) = (n : ℂ) * M := by
        have := hn
        field_simp at this
        linear_combination this
      have hjz : (j : ℤ) = n * M := by exact_mod_cast hjn
      have hn0 : 0 ≤ n := by
        by_contra hneg; push_neg at hneg
        have : n * (M : ℤ) < 0 := Int.mul_neg_of_neg_of_pos hneg (by exact_mod_cast Nat.pos_of_ne_zero hM0)
        omega
      obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      have hjc : j = c * M := by exact_mod_cast hjz
      have hcr : c < r := by
        have : c * M < r * M := by rw [← hjc, ← hM]; exact hj
        exact Nat.lt_of_mul_lt_mul_right this
      exact hne c hcr (by rw [hdiv]; exact hjc)
    rw [geom_sum_eq hz1, SHORAux.zpow_M j M hM0]
    simp
