-- Prove2me | solution 1 for GRH.higher_prime_power_slope_tail_dyadic_energy
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:20:53.497049+00:00
-- url     : https://prove2.me/submissions/f9f41388-914d-45e9-ac5b-87cf4f01e0ed

import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Mathlib

open Finset ArithmeticFunction

theorem solution : ∃ E : ℝ, 0 ≤ E ∧ ∀ (b : ℕ → ℝ), (∀ n, |b n| ≤ 1) →
    let f : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt n) * b n / n
    let T : ℕ → ℝ := fun k => (∑' n : ℕ, f n) - ∑ n ∈ range (k+1), f n
    (∀ k : ℕ, 1 ≤ k → |T k| ≤ E/Real.sqrt k) ∧
      ∀ Y : ℕ, 1 ≤ Y → ∑ k ∈ Ico Y (2*Y), (T k)^2 ≤ E^2 := by
  obtain ⟨E, hE, hcompare⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  refine ⟨E,hE,?_⟩; intro b hb
  let f : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt n) * b n / n
  let T : ℕ → ℝ := fun k => (∑' n : ℕ, f n) - ∑ n ∈ range (k+1), f n
  have hs : Summable f := (hcompare b hb).1
  have pointwise (k : ℕ) (hk : 1 ≤ k) : |T k| ≤ E/Real.sqrt k := by
    let v : ℕ → ℝ := fun n => if k < n then b n else 0
    have hv (n : ℕ) : |v n| ≤ 1 := by dsimp only [v]; split_ifs <;> simp [hb]
    have h := ((hcompare v hv).2 k hk 0)
    have zero (n : ℕ) (hmem : n ∈ range (k+1)) : v n = 0 := by
      have hn : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hmem)
      simp [v, not_lt.mpr hn]
    have z₁ : (∑ n ∈ range (k+1), vonMangoldt n * v n * max ((k:ℝ)/n-1) 0) = 0 :=
      sum_eq_zero fun n hn => by simp [zero n hn]
    have z₂ : (∑ n ∈ range (k+1) with n.Prime, vonMangoldt n * v n * max ((k:ℝ)/n-1) 0) = 0 :=
      sum_eq_zero fun n hn => by simp [zero n (mem_filter.mp hn).1]
    have splitSum := hs.sum_add_tsum_compl (s := range (k+1))
    rw [_root_.tsum_subtype] at splitSum
    have tails : (∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * v n / n) = T k := by
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm, ← splitSum]
      congr 1
      apply tsum_congr; intro n
      by_cases hn : k < n
      · simp [v, f, hn, Set.indicator]
      · simp [v, f, hn, Set.indicator]
    rw [z₁, z₂, tails] at h
    simp only [mul_zero, add_zero, zero_add, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg k)] at h
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    calc |T k| ≤ E*Real.sqrt k / k := (le_div_iff₀ hk').mpr (by simpa only [mul_comm] using h)
      _ = E/Real.sqrt k := by rw [mul_div_assoc, Real.sqrt_div_self']; ring
  refine ⟨pointwise, ?_⟩; intro Y hY
  have hY' : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  change (∑ k ∈ Ico Y (2*Y), (T k)^2) ≤ E^2
  calc _ ≤ ∑ k ∈ Ico Y (2*Y), E^2/(Y:ℝ) := by
          apply sum_le_sum; intro k hk
          have hyk := (mem_Ico.mp hk).1
          calc (T k)^2 = |T k|^2 := (sq_abs _).symm
            _ ≤ (E/Real.sqrt k)^2 := pow_le_pow_left₀ (abs_nonneg _) (pointwise _ (hY.trans hyk)) _
            _ = E^2/(k:ℝ) := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            _ ≤ E^2/(Y:ℝ) := div_le_div_of_nonneg_left (sq_nonneg _) hY' (by exact_mod_cast hyk)
    _ = E^2 := by
      simp only [sum_const, Nat.card_Ico, show 2*Y-Y=Y by omega, nsmul_eq_mul]
      field_simp
