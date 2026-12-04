-- Prove2me | solution 1 for DynHaussler.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:29:37.711461+00:00
-- url     : https://prove2.me/submissions/ed945253-18ec-4a50-99d0-4a9f4852b0de

import Mathlib
import Definitions.hex_70.hex_a5.Def_DynHaussler_QCount

set_option autoImplicit false

open DynHaussler

namespace DHAux

theorem conv (d ℓ : ℕ) :
    ∑ i ∈ Finset.range (ℓ + 1), Nat.choose (d + i) d * Nat.choose (d + (ℓ - i)) d =
      Nat.choose (2 * d + 1 + ℓ) (2 * d + 1) := by
  have h : ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1)) * (PowerSeries.mk 1) ^ (d + 1) =
      (PowerSeries.mk 1) ^ ((2 * d + 1) + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.mk_one_pow_eq_mk_choose_add] at h
  have h2 := PowerSeries.ext_iff.mp h ℓ
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simp only [PowerSeries.coeff_mk] at h2
  exact_mod_cast h2

theorem conv' (m ℓ : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (ℓ + 1), Nat.choose (m + i - 1) i * Nat.choose (m + (ℓ - i) - 1) (ℓ - i) =
      Nat.choose (2 * m + ℓ - 1) ℓ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have e : ∀ j, (d + 1 + j - 1).choose j = (d + j).choose d := fun j => by
    rw [show d + 1 + j - 1 = d + j by omega, Nat.choose_symm_add]
  simp only [e]
  rw [show 2 * (d + 1) + ℓ - 1 = (2 * d + 1) + ℓ by omega, ← Nat.choose_symm_add]
  exact conv d ℓ

theorem nzero (i : ℕ) (hi : 1 ≤ i) : nCount i 0 = 0 := by
  unfold nCount
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem nconv (m ℓ : ℕ) :
    ∑ i ∈ Finset.range (ℓ + 1), nCount i m * nCount (ℓ - i) m = nCount ℓ (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases ℓ with _ | ℓ
    · simp [nCount]
    · rw [show 2 * 0 = 0 from rfl, nzero _ (by omega)]
      apply Finset.sum_eq_zero
      intro i _
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [show ℓ + 1 - 0 = ℓ + 1 from rfl, nzero (ℓ + 1) (by omega), mul_zero]
      · rw [nzero i h, zero_mul]
  · unfold nCount
    have h : ∀ i ∈ Finset.range (ℓ + 1),
        2 ^ i * (m + i - 1).choose i * (2 ^ (ℓ - i) * (m + (ℓ - i) - 1).choose (ℓ - i)) =
          2 ^ ℓ * ((m + i - 1).choose i * (m + (ℓ - i) - 1).choose (ℓ - i)) := by
      intro i hi
      have hi' : i ≤ ℓ := by have := Finset.mem_range.mp hi; omega
      have e : 2 ^ ℓ = 2 ^ i * 2 ^ (ℓ - i) := by rw [← pow_add]; congr 1; omega
      rw [e]
      ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, conv' m ℓ hm]

theorem p3 (m d : ℕ) :
    ∑ i ∈ Finset.range d, nCount i m * QCount (d - i) m ≤ QCount d (2 * m) := by
  unfold QCount
  have h1 : ∑ ℓ ∈ Finset.range (d + 1), nCount ℓ (2 * m) =
      ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1 - i), nCount i m * nCount k m := by
    rw [← Finset.sum_range_diag_flip (d + 1) (fun i k => nCount i m * nCount k m)]
    exact Finset.sum_congr rfl (fun ℓ _ => (nconv m ℓ).symm)
  rw [h1, Finset.sum_range_succ]
  refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < d := Finset.mem_range.mp hi
  rw [Finset.mul_sum, show d - i + 1 = d + 1 - i by omega]

theorem hockey (m r : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (r + 1), (m + i - 1).choose i = (m + r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show m + (r + 1) - 1 = m + r by omega,
      show m + (r + 1) = (m + r) + 1 from rfl, Nat.choose_succ_succ]

theorem p1a (m r : ℕ) (hm : 1 ≤ m) : QCount r m ≤ 2 ^ r * (m + r).choose r := by
  unfold QCount nCount
  rw [← hockey m r hm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi' : i ≤ r := by have := Finset.mem_range.mp hi; omega
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi')

theorem p1b (m r : ℕ) (hr : 1 ≤ r) :
    (2 : ℝ) ^ r * ((m + r).choose r : ℝ) ≤ (2 * Real.exp 1 * (1 + (m : ℝ) / r)) ^ r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (((m + r).choose r : ℕ) : ℝ) ≤ (((m + r : ℕ) : ℝ)) ^ r / (r.factorial : ℝ) :=
    Nat.choose_le_pow_div r (m + r)
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have e1 : (((m + r : ℕ) : ℝ)) ^ r / (r.factorial : ℝ) =
      (1 + (m : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
    have e0 : 1 + (m : ℝ) / r = ((m + r : ℕ) : ℝ) / r := by
      push_cast
      field_simp
      ring
    rw [e0, div_pow]
    field_simp
  have h3 : (((m + r).choose r : ℕ) : ℝ) ≤ (1 + (m : ℝ) / r) ^ r * Real.exp r := by
    rw [e1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [mul_pow, mul_pow, Real.exp_one_pow]
  calc (2 : ℝ) ^ r * ((m + r).choose r : ℝ)
      ≤ 2 ^ r * ((1 + (m : ℝ) / r) ^ r * Real.exp r) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end DHAux

theorem solution :
    (∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
      (QCount r m : ℝ) ≤ 2 ^ r * (Nat.choose (m + r) r : ℝ) ∧
      2 ^ r * (Nat.choose (m + r) r : ℝ) ≤ (2 * Real.exp 1 * (1 + (m : ℝ) / r)) ^ r) ∧
    (∀ m ℓ : ℕ, ∑ i ∈ Finset.range (ℓ + 1), nCount i m * nCount (ℓ - i) m = nCount ℓ (2 * m)) ∧
    (∀ m d : ℕ, 1 ≤ d →
      ∑ i ∈ Finset.range d, nCount i m * QCount (d - i) m ≤ QCount d (2 * m)) := by
  refine ⟨fun m r hm hr => ⟨?_, DHAux.p1b m r hr⟩, fun m ℓ => DHAux.nconv m ℓ,
    fun m d _ => DHAux.p3 m d⟩
  exact_mod_cast DHAux.p1a m r hm
