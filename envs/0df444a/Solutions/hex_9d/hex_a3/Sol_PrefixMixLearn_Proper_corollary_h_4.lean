-- Prove2me | solution 1 for PrefixMixLearn.Proper.corollary_h_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:55:58.597628+00:00
-- url     : https://prove2.me/submissions/b4398f59-eb4e-42e4-b0d6-235ade11f0ab

import Mathlib
import Definitions.hex_9f.hex_d7.Def_PrefixMixLearn_Proper_Ledger

open PrefixMixLearn.Proper

namespace PrefixMixAux

theorem m0_lb (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) : α ^ 5 / 32768 ≤ ledgerM0 α := by
  obtain ⟨u, hu⟩ : ∃ u, u = uOf α := ⟨_, rfl⟩
  have hudef : u = α * (1 - α) := by rw [hu]; rfl
  have hu0 : 0 < u := by rw [hudef]; exact mul_pos hα0 (by linarith)
  have hu4 : u ≤ 1 / 4 := by rw [hudef]; nlinarith [sq_nonneg (α - 1 / 2)]
  have huα : u ≤ α := by rw [hudef]; nlinarith
  have hαu : α / 2 ≤ u := by rw [hudef]; nlinarith
  have hc : α ^ 5 / 32768 ≤ u ^ 5 / 1024 := by
    have h1 : (α / 2) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by positivity) hαu 5
    have e : (α / 2) ^ 5 = α ^ 5 / 32 := by ring
    rw [e] at h1
    linarith
  refine le_trans hc ?_
  have hu2 : u ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hu0.le hu4 2
    norm_num at this
    exact this
  have hu3 : u ^ 3 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hu0.le hu4 3
    norm_num at this
    exact this
  have hu4' : u ^ 4 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ hu0.le hu4 4
    norm_num at this
    exact this
  have hu5 : u ^ 5 ≤ 1 / 1024 := by
    have := pow_le_pow_left₀ hu0.le hu4 5
    norm_num at this
    exact this
  have hu5' : u ^ 5 ≤ u / 256 := by
    have := mul_le_mul_of_nonneg_left hu4' hu0.le
    nlinarith [this]
  have hsq : u ^ 2 ≤ u / 4 := by nlinarith
  obtain ⟨C, hC⟩ : ∃ C, C = ledgerCstar α := ⟨_, rfl⟩
  have hCdef : C = 3 + 1 / (16 * u ^ 3) := by rw [hC, hu]; rfl
  have hC0 : 0 < C := by rw [hCdef]; positivity
  have hC' : C * (8 * u ^ 3) ≤ 1 := by
    have e : C * (8 * u ^ 3) = 24 * u ^ 3 + 1 / 2 := by
      rw [hCdef]
      field_simp
      ring
    rw [e]
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = ledgerC4 α := ⟨_, rfl⟩
  have hDdef : D = 3 + 1 / (4 * u ^ 2) := by rw [hD, hu]; rfl
  have hD0 : 0 < D := by rw [hDdef]; positivity
  have hD' : D * (2 * u ^ 2) ≤ 1 := by
    have e : D * (2 * u ^ 2) = 6 * u ^ 2 + 1 / 2 := by
      rw [hDdef]
      field_simp
      ring
    rw [e]
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = ledgerBstar α := ⟨_, rfl⟩
  have hBdef : B = (16 * C + 1) / u := by rw [hB, hC, hu]; rfl
  have hB0 : 0 < B := by rw [hBdef]; positivity
  have hB' : B * u ^ 4 ≤ 3 := by
    have e : B * u ^ 4 = (16 * C + 1) * u ^ 3 := by
      rw [hBdef]
      field_simp
    rw [e]
    nlinarith [hC']
  have hsq1 : (D * (2 * u ^ 2)) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ D * (2 * u ^ 2) := by positivity
    nlinarith
  unfold ledgerM0 ledgerR0 ledgerSmallC0 ledgerBigC0 ledgerP0 ledgerCTV
  rw [← hC, ← hB, ← hD, ← hu]
  refine le_min ?_ (le_min ?_ (le_min (le_min ?_ (le_min ?_ ?_)) (le_min ?_ (le_min ?_
    (le_min ?_ (le_min ?_ ?_))))))
  · linarith
  · linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℝ) ≤ u ^ 2 / 2048),
      sq_nonneg u]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB' (by positivity : (0 : ℝ) ≤ u / 256)]
  · linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℝ) ≤ u ^ 2 / 1024)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℝ) ≤ u ^ 2 / 64)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ u / 512)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB' (by positivity : (0 : ℝ) ≤ u / 256)]
  · have e : (2 : ℝ) ^ (-20 : ℤ) = 1 / 1048576 := by norm_num
    rw [e]
    linarith

end PrefixMixAux

theorem solution (α θ : ℚ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 + (θ : ℝ)) * kappa α ^ (-20 : ℤ) < (2 : ℝ) ^ 321 * (α : ℝ) ^ (-100 : ℤ) := by
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hα1
    push_cast at h
    linarith
  have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
  have hθ0' : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hm := PrefixMixAux.m0_lb α hα0' hα1'
  obtain ⟨m, hmdef⟩ : ∃ m, m = ledgerM0 (α : ℝ) := ⟨_, rfl⟩
  rw [← hmdef] at hm
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hκ : m / 2 < kappa α := by
    unfold kappa
    rw [← hmdef]
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌈Real.logb 2 (1 / m)⌉ := ⟨_, rfl⟩
    rw [← hn]
    have h1 : ((n - 1 : ℤ) : ℝ) < Real.logb 2 (1 / m) := by
      have := Int.ceil_lt_add_one (Real.logb 2 (1 / m))
      rw [← hn] at this
      push_cast
      linarith
    have h2 : (2 : ℝ) ^ (n - 1) < 1 / m := by
      rw [← Real.rpow_intCast]
      calc (2 : ℝ) ^ (((n - 1 : ℤ)) : ℝ) < (2 : ℝ) ^ (Real.logb 2 (1 / m)) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
        _ = 1 / m := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hP : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
    rw [zpow_sub_one₀ (by norm_num)] at h2
    have hP2 : (2 : ℝ) ^ n < 2 * (1 / m) := by linarith
    rw [zpow_neg, ← one_div, lt_div_iff₀ hP]
    calc m / 2 * (2 : ℝ) ^ n < m / 2 * (2 * (1 / m)) := mul_lt_mul_of_pos_left hP2 (by positivity)
      _ = 1 := by field_simp
  have hκ0 : 0 < kappa α := lt_trans (by positivity) hκ
  simp only [zpow_neg, zpow_ofNat]
  have h20 : (kappa α ^ 20)⁻¹ < ((m / 2) ^ 20)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ hκ (by positivity) (by norm_num))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 65536 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; norm_num
  have hK2 : 2 * K ^ 20 = (2 : ℝ) ^ 321 := by
    have h16 : (65536 : ℝ) = 2 ^ 16 := by norm_num
    rw [hK, h16, ← pow_mul, ← pow_succ']
  have h4 : ((α : ℝ) ^ 5 / K) ^ 20 ≤ (m / 2) ^ 20 :=
    pow_le_pow_left₀ (by positivity) (by rw [hK]; linarith) 20
  have h5 : ((m / 2) ^ 20)⁻¹ ≤ (((α : ℝ) ^ 5 / K) ^ 20)⁻¹ := inv_anti₀ (by positivity) h4
  have e : (((α : ℝ) ^ 5 / K) ^ 20)⁻¹ = K ^ 20 * ((α : ℝ) ^ 100)⁻¹ := by
    rw [div_pow, inv_div, ← pow_mul, div_eq_mul_inv]
  have hA : 0 ≤ ((m / 2) ^ 20)⁻¹ := by positivity
  calc (1 + (θ : ℝ)) * (kappa α ^ 20)⁻¹ < (1 + (θ : ℝ)) * ((m / 2) ^ 20)⁻¹ :=
        mul_lt_mul_of_pos_left h20 (by positivity)
    _ ≤ 2 * ((m / 2) ^ 20)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hA
    _ ≤ 2 * (K ^ 20 * ((α : ℝ) ^ 100)⁻¹) := by rw [← e]; linarith
    _ = 2 ^ 321 * ((α : ℝ) ^ 100)⁻¹ := by rw [← hK2, mul_assoc]
