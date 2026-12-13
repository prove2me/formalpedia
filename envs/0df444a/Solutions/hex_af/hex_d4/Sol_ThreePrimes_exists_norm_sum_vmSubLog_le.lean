-- Prove2me | solution 1 for ThreePrimes.exists_norm_sum_vmSubLog_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:29:52.246629+00:00
-- url     : https://prove2.me/submissions/4004eb79-eefe-4483-8d45-4addb57fe0ee

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_80.hex_a0.Thm_ElliottHalberstam_norm_sum_le_of_smooth
import Theorems.hex_58.hex_21.Thm_ThreePrimes_exists_norm_sum_vmSubLog_smooth_le
import Theorems.hex_c3.hex_dd.Thm_ThreePrimes_norm_vmSubLog_le

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by
  obtain ⟨C, hC, y₀, hSm⟩ := exists_norm_sum_vmSubLog_smooth_le k
  obtain ⟨K, hK, hpoly⟩ := exists_polylog_le_rpow (B := ((k + 1 : ℕ) : ℝ)) (δ := 1)
    (by exact_mod_cast Nat.succ_pos k) one_pos
  refine ⟨(4 * 2 ^ (k + 1) + 1) * C + 3 ^ (k + 1) + 3 ^ (k + 1) * K, by positivity,
    max y₀ (Real.exp 1), fun y hy ↦ ?_⟩
  have hy₀ : y₀ ≤ y := (le_max_left _ _).trans hy
  have hye : Real.exp 1 ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := (Real.exp_pos 1).trans_le hye
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp (1 : ℝ); linarith
  set L : ℝ := Real.log y with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hye
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  set D : ℝ := (L ^ (1 / 16 : ℝ)) ^ (k + 1) with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  have hD0 : 0 < D := by linarith
  set h : ℝ := y / D with hh
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhy : h ≤ y := by rw [hh]; exact div_le_self hy0.le hD1
  have hhD : h * D = y := by rw [hh]; field_simp
  set Lam : ℝ := (L ^ (7 / 8 : ℝ)) ^ (k + 1) with hLam
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  set Θ : ℝ := (L ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
  have hΘ1 : 1 ≤ Θ := one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  have hLamD : Lam * D = Θ := by
    rw [hLam, hD, hΘ, ← mul_pow, ← Real.rpow_add hL0]; norm_num
  have hLpow : L ^ (k + 1) = Θ * D := by
    rw [hΘ, hD, ← mul_pow, ← Real.rpow_add hL0]; norm_num
  -- `log (y + h) ≤ 2 L`
  have hlog2 : Real.log (y + h) ≤ 2 * L := by
    have h1 : Real.log (y + h) ≤ Real.log (2 * y) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hy0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hlogyh : L ≤ Real.log (y + h) := Real.log_le_log hy0 (by linarith)
  -- the smoothed sums
  have hS1 : ‖smoothSum (vmSubLog k) y‖ ≤ C * y * Lam := hSm y hy₀
  have hS2 : ‖smoothSum (vmSubLog k) (y + h)‖ ≤ C * (2 * y) * (2 ^ (k + 1) * Lam) := by
    refine (hSm (y + h) (by linarith)).trans ?_
    have h78 : Real.log (y + h) ^ (7 / 8 : ℝ) ≤ 2 * L ^ (7 / 8 : ℝ) := by
      calc Real.log (y + h) ^ (7 / 8 : ℝ) ≤ (2 * L) ^ (7 / 8 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hlog2 (by norm_num)
        _ = 2 ^ (7 / 8 : ℝ) * L ^ (7 / 8 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
        _ ≤ 2 * L ^ (7 / 8 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0.le _)
            calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hpow : (Real.log (y + h) ^ (7 / 8 : ℝ)) ^ (k + 1) ≤ 2 ^ (k + 1) * Lam := by
      rw [hLam, ← mul_pow]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) h78 _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) hpow
      (pow_nonneg (Real.rpow_nonneg (by linarith) _) _) (by positivity)
  -- the trivial bound on the short interval
  set β : ℝ := (3 * L) ^ (k + 1) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβb : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖vmSubLog k n‖ ≤ β := by
    intro n hn
    have hn' := mem_Ioc.1 hn
    have hn1 : 1 ≤ n := by omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y + h := (Nat.cast_le.2 hn'.2).trans (Nat.floor_le (by linarith))
    have hlogn : Real.log n ≤ 2 * L := (Real.log_le_log (by linarith) hny).trans hlog2
    refine (norm_vmSubLog_le k hn1).trans (pow_le_pow_left₀ ?_ (by linarith) _)
    have := Real.log_nonneg hn1'; linarith
  have hmain := norm_sum_le_of_smooth (vmSubLog k) hy0 hh0 hβ0 hβb
  refine hmain.trans ?_
  -- first term
  have ht1 : ((y + h) * ‖smoothSum (vmSubLog k) (y + h)‖ + y * ‖smoothSum (vmSubLog k) y‖) / h
      ≤ (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) := by
    rw [div_le_iff₀ hh0]
    have e : (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) * h = (4 * 2 ^ (k + 1) + 1) * C * y * y * Lam := by
      rw [← hLamD, ← hhD]; ring
    rw [e]
    have a1 : (y + h) * ‖smoothSum (vmSubLog k) (y + h)‖
        ≤ (2 * y) * (C * (2 * y) * (2 ^ (k + 1) * Lam)) :=
      mul_le_mul (by linarith) hS2 (norm_nonneg _) (by linarith)
    have a2 : y * ‖smoothSum (vmSubLog k) y‖ ≤ y * (C * y * Lam) :=
      mul_le_mul_of_nonneg_left hS1 hy0.le
    calc _ ≤ (2 * y) * (C * (2 * y) * (2 ^ (k + 1) * Lam)) + y * (C * y * Lam) :=
          add_le_add a1 a2
      _ = (4 * 2 ^ (k + 1) + 1) * C * y * y * Lam := by ring
  -- second term
  have ht2 : (h + 1) * β ≤ (3 ^ (k + 1) + 3 ^ (k + 1) * K) * (y * Θ) := by
    have b1 : h * β = 3 ^ (k + 1) * (y * Θ) := by
      rw [hβ, mul_pow, hLpow, ← hhD]; ring
    have b2 : β ≤ 3 ^ (k + 1) * K * (y * Θ) := by
      have h1 := hpoly y hy1
      rw [Real.rpow_natCast, Real.rpow_one] at h1
      have h2 : L ^ (k + 1) ≤ (2 + L) ^ (k + 1) := pow_le_pow_left₀ hL0.le (by linarith) _
      have h3 : y ≤ y * Θ := le_mul_of_one_le_right hy0.le hΘ1
      rw [hβ, mul_pow]
      calc 3 ^ (k + 1) * L ^ (k + 1) ≤ 3 ^ (k + 1) * (K * y) :=
            mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
        _ ≤ 3 ^ (k + 1) * (K * (y * Θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK.le) (by positivity)
        _ = 3 ^ (k + 1) * K * (y * Θ) := by ring
    calc (h + 1) * β = h * β + β := by ring
      _ ≤ 3 ^ (k + 1) * (y * Θ) + 3 ^ (k + 1) * K * (y * Θ) := by rw [b1]; linarith
      _ = (3 ^ (k + 1) + 3 ^ (k + 1) * K) * (y * Θ) := by ring
  calc _ ≤ (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) + (3 ^ (k + 1) + 3 ^ (k + 1) * K) * (y * Θ) :=
        add_le_add ht1 ht2
    _ = ((4 * 2 ^ (k + 1) + 1) * C + 3 ^ (k + 1) + 3 ^ (k + 1) * K) * y * Θ := by ring
