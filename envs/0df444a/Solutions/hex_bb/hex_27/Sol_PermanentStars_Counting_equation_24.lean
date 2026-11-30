-- Prove2me | solution 1 for PermanentStars.Counting.equation_24
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T15:04:23.3793+00:00
-- url     : https://prove2.me/submissions/99d27672-c673-4e37-a6db-fa08cd99ea4b

import Definitions.hex_d7.hex_30.Def_PermanentStars_Counting_Partitions

open PermanentStars.Counting

theorem solution (n : ℕ) (c a : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (ha : 0 ≤ a) (ha2 : a ≤ 1 / c) :
    binomialBudget n a c ≤ (n + 1 : ℝ) *
      Real.rpow 2 ((n : ℝ) * (entropy a - a * (Real.log (c - 1) / Real.log 2))) := by
  have hc1 : 0 < c - 1 := by linarith
  have hcpos : 0 < c := by linarith
  have hlt1 : a < 1 := by
    have : 1 / c < 1 := by rw [div_lt_one hcpos]; exact hc
    linarith
  have hac : a * c ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ha2 hcpos.le
    rwa [one_div, inv_mul_cancel₀ hcpos.ne'] at this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E := Real.exp ((n : ℝ) * Real.binEntropy a - (n : ℝ) * a * Real.log (c - 1)) with hE
  have hR : Real.rpow 2 ((n : ℝ) * (entropy a - a * (Real.log (c - 1) / Real.log 2))) = E := by
    rw [show Real.rpow 2 ((n : ℝ) * (entropy a - a * (Real.log (c - 1) / Real.log 2)))
        = (2:ℝ) ^ ((n : ℝ) * (entropy a - a * (Real.log (c - 1) / Real.log 2))) from rfl,
      Real.rpow_def_of_pos (by norm_num), hE, entropy]
    congr 1
    field_simp
  rw [hR]
  have hfl : (⌊a * n⌋₊ : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have hfln : ⌊a * n⌋₊ ≤ n := by
    have : a * (n:ℝ) ≤ n := by nlinarith
    exact_mod_cast hfl.trans this
  have hterm : ∀ p ∈ Finset.range (⌊a * n⌋₊ + 1), (n.choose p : ℝ) * (c - 1)⁻¹ ^ p ≤ E := by
    intro p hp
    have hp' : p ≤ ⌊a * n⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hpn : p ≤ n := hp'.trans hfln
    have hpa : (p : ℝ) ≤ a * n := (Nat.cast_le.mpr hp').trans hfl
    rcases ha.eq_or_lt with h0 | h0
    · subst h0
      have : p = 0 := by simpa using hp'
      subst this
      simp [hE, Real.binEntropy]
    · have h1a : 0 < 1 - a := by linarith
      -- binomial term ≤ 1
      have hsum : ∑ k ∈ Finset.range (n + 1), a ^ k * (1 - a) ^ (n - k) * (n.choose k : ℝ) = 1 := by
        rw [← add_pow]; simp
      have hkey : a ^ p * (1 - a) ^ (n - p) * (n.choose p : ℝ) ≤ 1 := by
        refine le_trans ?_ hsum.le
        exact Finset.single_le_sum (f := fun k => a ^ k * (1 - a) ^ (n - k) * (n.choose k : ℝ))
          (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hpn))
      have e1 : a ^ p = Real.exp (Real.log a * p) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos h0]
      have e2 : (1 - a) ^ (n - p) = Real.exp (Real.log (1 - a) * ((n:ℝ) - p)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1a, Nat.cast_sub hpn]
      have e3 : (c - 1)⁻¹ ^ p = Real.exp (-(Real.log (c - 1)) * p) := by
        rw [inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hc1, ← Real.exp_neg]; ring_nf
      set X := Real.log a * p + Real.log (1 - a) * ((n:ℝ) - p) with hX
      have hkey' : (n.choose p : ℝ) * Real.exp X ≤ 1 := by
        rw [e1, e2, ← Real.exp_add] at hkey; linarith
      have hC : (n.choose p : ℝ) ≤ Real.exp (-X) := by
        calc (n.choose p : ℝ) = (n.choose p : ℝ) * Real.exp X * Real.exp (-X) := by
              rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ 1 * Real.exp (-X) := mul_le_mul_of_nonneg_right hkey' (Real.exp_pos _).le
          _ = Real.exp (-X) := one_mul _
      have hL : 0 ≤ Real.log (1 - a) - Real.log a - Real.log (c - 1) := by
        rw [sub_sub, ← Real.log_mul h0.ne' hc1.ne', sub_nonneg]
        apply Real.log_le_log (by positivity); nlinarith
      have hBE : Real.binEntropy a = -(a * Real.log a) - (1 - a) * Real.log (1 - a) := by
        rw [Real.binEntropy, Real.log_inv, Real.log_inv]; ring
      calc (n.choose p : ℝ) * (c - 1)⁻¹ ^ p ≤ Real.exp (-X) * Real.exp (-(Real.log (c - 1)) * p) := by
            rw [e3]; exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        _ = Real.exp (-X + -(Real.log (c - 1)) * p) := (Real.exp_add _ _).symm
        _ ≤ E := by
            rw [hE]; apply Real.exp_le_exp.mpr
            rw [hBE, hX]
            nlinarith [mul_nonneg (sub_nonneg.mpr hpa) hL]
  calc binomialBudget n a c = ∑ p ∈ Finset.range (⌊a * n⌋₊ + 1), (n.choose p : ℝ) * (c - 1)⁻¹ ^ p := rfl
    _ ≤ ∑ p ∈ Finset.range (⌊a * n⌋₊ + 1), E := Finset.sum_le_sum hterm
    _ = (⌊a * n⌋₊ + 1 : ℕ) * E := by simp
    _ ≤ (n + 1 : ℝ) * E := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        push_cast; exact_mod_cast Nat.add_le_add_right hfln 1
