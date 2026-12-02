-- Prove2me | solution 1 for MultiChoiceSecretary.Alg.binomial_min_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:29:41.258057+00:00
-- url     : https://prove2.me/submissions/020e67b5-a6c9-4e9b-863c-8cfa2bb9b854

import Mathlib
import Definitions.hex_f8.hex_b2.Def_MultiChoiceSecretary_Alg_Setting

set_option autoImplicit false
open scoped BigOperators

private theorem a179_combin_bin_moments (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ)) = (2 : ℝ)^n ∧
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * r) =
      n * (2 : ℝ)^n / 2 ∧
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (r : ℝ)^2) =
      ((n : ℝ)^2 + n) * (2 : ℝ)^n / 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have s0 := Finset.sum_choose_succ_mul (fun _ _ => (1 : ℝ)) n
    have s1 := Finset.sum_choose_succ_mul (fun r _ => (r : ℝ)) n
    have s2 := Finset.sum_choose_succ_mul (fun r _ => (r : ℝ)^2) n
    simp only [mul_one] at s0
    simp only [Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib,
      mul_one] at s1
    have e2 : (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * ((r + 1 : ℕ) : ℝ)^2) =
        (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (r : ℝ)^2) +
        2 * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * r) +
        (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      push_cast
      ring
    rw [e2] at s2
    rw [h0] at s0
    rw [h0, h1] at s1
    rw [h0, h1, h2] at s2
    constructor
    · simpa only [Nat.succ_eq_add_one, pow_succ, mul_two] using s0
    constructor
    · simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ] using
        s1.trans (by ring)
    · simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ] using
        s2.trans (by ring)

private theorem a179_combin_bin_deviation (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
      ((r : ℝ) - (n : ℝ)/2)^2) = (n : ℝ) * (2 : ℝ)^n / 4 := by
  rcases a179_combin_bin_moments n with ⟨h0, h1, h2⟩
  calc
    _ = (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (r : ℝ)^2) -
        (n : ℝ) * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * r) +
        ((n : ℝ)^2 / 4) * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = _ := by rw [h0, h1, h2]; ring

private theorem a179_combin_bin_abs (n : ℕ) (hn : 0 < n) :
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
      |(r : ℝ) - (n : ℝ)/2|) ≤ (2 : ℝ)^n * Real.sqrt n / 2 := by
  rcases a179_combin_bin_moments n with ⟨h0, h1, h2⟩
  have hd := a179_combin_bin_deviation n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hs2 : (Real.sqrt n)^2 = n := Real.sq_sqrt hnR.le
  have hb : ∀ r : ℕ, Real.sqrt n * |(r : ℝ) - (n : ℝ)/2| ≤
      ((r : ℝ) - (n : ℝ)/2)^2 + (n : ℝ)/4 := by
    intro r
    nlinarith [sq_nonneg (|(r : ℝ) - (n : ℝ)/2| - Real.sqrt n / 2),
      sq_abs ((r : ℝ) - (n : ℝ)/2)]
  have hh := Finset.sum_le_sum (s := Finset.range (n+1)) (fun r hr =>
    mul_le_mul_of_nonneg_left (hb r) (Nat.cast_nonneg (n.choose r)))
  have hsums : (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
      (Real.sqrt n * |(r : ℝ) - (n : ℝ)/2|)) =
      Real.sqrt n * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
        |(r : ℝ) - (n : ℝ)/2|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hsums] at hh
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hh
  rw [hd, h0] at hh
  apply (mul_le_mul_iff_of_pos_left hs).mp
  calc
    _ ≤ (n : ℝ) * 2^n / 2 := by linarith
    _ = (Real.sqrt n)^2 * 2^n / 2 := by rw [hs2]
    _ = _ := by ring

theorem solution (k : ℕ) (hk : 1 ≤ k) (v : ℝ) (hv : 0 ≤ v) :
    (1 - 1 / (2 * Real.sqrt k)) * (v / 2) ≤
      ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) / 2 ^ k *
        (min (r : ℝ) ((k : ℝ) / 2) / k * v) := by
  rcases a179_combin_bin_moments k with ⟨h0, h1, h2⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hkR
  have hsq : (Real.sqrt k)^2 = k := Real.sq_sqrt hkR.le
  have hpow : (0 : ℝ) < 2^k := by positivity
  have ha := a179_combin_bin_abs k (by omega)
  have hmin : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
      min (r : ℝ) ((k : ℝ)/2)) =
      ((k : ℝ) * 2^k - ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        |(r : ℝ) - (k : ℝ)/2|) / 2 := by
    calc
      _ = ((∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * r) +
          ((k : ℝ)/2) * (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) -
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
            |(r : ℝ) - (k : ℝ)/2|) / 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r hr
        rw [min_def]
        split_ifs with h
        · rw [abs_of_nonpos (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith)]
          ring
      _ = _ := by rw [h0, h1]; ring
  have hminbound : (2 : ℝ)^k * ((k : ℝ)/2 - Real.sqrt k / 4) ≤
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        min (r : ℝ) ((k : ℝ)/2) := by
    rw [hmin]
    linarith
  have hIcc : (∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) / 2 ^ k *
      (min (r : ℝ) ((k : ℝ) / 2) / k * v)) =
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        min (r : ℝ) ((k : ℝ)/2)) * (v / ((2 : ℝ)^k * k)) := by
    have hset : Finset.range (k+1) = insert 0 (Finset.Icc 1 k) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [Finset.sum_mul, hset, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, min_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ)/2),
      mul_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hIcc]
  calc
    (1 - 1 / (2 * Real.sqrt k)) * (v / 2) =
        ((2 : ℝ)^k * ((k : ℝ)/2 - Real.sqrt k / 4)) *
          (v / ((2 : ℝ)^k * k)) := by
      field_simp
      nlinarith [hsq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hminbound (by positivity)
