-- Prove2me | solution 1 for ThreePrimes.exists_norm_sum_vmSub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:31:57.257837+00:00
-- url     : https://prove2.me/submissions/4192c08e-9e55-4f23-8d4e-d57cccbd37ba

import Mathlib
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_4e.hex_d1.Thm_ElliottHalberstam_norm_sum_mul_le_abel_aux
import Theorems.hex_c3.hex_dd.Thm_ThreePrimes_norm_vmSubLog_le
import Theorems.hex_25.hex_23.Thm_ThreePrimes_exists_norm_sum_vmSubLog_le_of_le

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

theorem logInvPow_antitone (k : ℕ) {n : ℕ} (hn : 2 ≤ n) : logInvPow k (n + 1) ≤ logInvPow k n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  rw [logInvPow, logInvPow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hl.le (Real.log_le_log (by linarith) ?_) k)
  push_cast; linarith

theorem logInvPow_nonneg (k n : ℕ) : 0 ≤ logInvPow k n := by
  rw [logInvPow]
  exact inv_nonneg.2 (pow_nonneg (Real.log_natCast_nonneg n) k)

end ThreePrimes
end

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
set_option maxHeartbeats 1000000 in
theorem solution {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 1 ≤ x →
      ‖∑ n ∈ Ioc 0 ⌊x⌋₊, ((Λ n : ℂ) - 1)‖ ≤ C * x / Real.log x ^ A := by
  set k : ℕ := ⌈16 * A⌉₊ + 15 with hk
  have hkA : 16 * A + 15 ≤ (k : ℝ) := by
    rw [hk]; push_cast; linarith [Nat.le_ceil (16 * A)]
  obtain ⟨C₁, hC₁, hpart⟩ := exists_norm_sum_vmSubLog_le_of_le k
  obtain ⟨K, hK, hpoly⟩ := exists_polylog_le_rpow (B := A + 1) (δ := 1 / 2) (by linarith)
    (by norm_num)
  refine ⟨K + 2 ^ (k + 1) * C₁, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hsx1 : 1 ≤ √x := Real.one_le_sqrt.2 hx1
  have hsxx : √x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  set a : ℕ := ⌊√x⌋₊ with ha
  set N : ℕ := ⌊x⌋₊ with hN
  have ha1 : 1 ≤ a := by rw [ha]; exact Nat.le_floor (by exact_mod_cast hsx1)
  have haN : a ≤ N := Nat.floor_le_floor hsxx
  have hax : (a : ℝ) ≤ √x := Nat.floor_le (by linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  rw [← sum_Ioc_consecutive _ (Nat.zero_le a) haN]
  refine (norm_add_le _ _).trans ?_
  -- the terms `n ≤ √x`
  have hhead : ‖∑ n ∈ Ioc 0 a, ((Λ n : ℂ) - 1)‖ ≤ K * x / L ^ A := by
    have h1 : ‖∑ n ∈ Ioc 0 a, ((Λ n : ℂ) - 1)‖ ≤ √x * (1 + L) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ n ∈ Ioc 0 a, ‖(Λ n : ℂ) - 1‖ ≤ 1 + L := by
        intro n hn
        have hn1 : 1 ≤ n := (mem_Ioc.1 hn).1
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hnx : (n : ℝ) ≤ x := ((Nat.cast_le.2 (mem_Ioc.1 hn).2).trans hax).trans hsxx
        have := norm_vmSubLog_le 0 hn1
        rw [vmSubLog, pow_zero, mul_one, zero_add, pow_one] at this
        exact this.trans (by linarith [Real.log_le_log (by linarith) hnx])
      refine (sum_le_sum this).trans ?_
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hax (by linarith)
    refine h1.trans ?_
    rw [le_div_iff₀ hLA]
    have h2 := hpoly x hx1
    have h3 : (1 + L) * L ^ A ≤ (2 + L) ^ (A + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      exact mul_le_mul (Real.rpow_le_rpow hL0.le (by linarith) hA.le) (by linarith)
        (by linarith) (by positivity)
    have h4 : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
    rw [h4] at h2
    have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
    calc √x * (1 + L) * L ^ A = √x * ((1 + L) * L ^ A) := by ring
      _ ≤ √x * (K * √x) := mul_le_mul_of_nonneg_left (h3.trans h2) (by linarith)
      _ = K * (√x * √x) := by ring
      _ = K * x := by rw [hsq]
  -- the terms `√x < n ≤ x`, by partial summation
  set Θ : ℝ := (L ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  have htail : ‖∑ n ∈ Ioc a N, ((Λ n : ℂ) - 1)‖ ≤ 2 ^ (k + 1) * C₁ * x / L ^ A := by
    rw [← Ico_add_one_add_one_eq_Ioc]
    have hcongr : ∑ n ∈ Ico (a + 1) (N + 1), ((Λ n : ℂ) - 1)
        = ∑ n ∈ Ico (a + 1) (N + 1), vmSubLog k n * ((logInvPow k n : ℝ) : ℂ) := by
      refine sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := by have := (mem_Ico.1 hn).1; omega
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hl : Real.log n ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [vmSubLog, logInvPow, mul_assoc]
      push_cast
      rw [mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hl)), mul_one]
    rw [hcongr]
    have hB : ∀ m, a + 1 ≤ m → m ≤ N + 1 →
        ‖∑ n ∈ Ico (a + 1) m, vmSubLog k n‖ ≤ 2 * C₁ * x * Θ := by
      intro m ham hmN
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Ico_add_one_add_one_eq_Ioc]
      have he : ∑ n ∈ Ioc a m', vmSubLog k n
          = ∑ n ∈ Ioc 0 m', vmSubLog k n - ∑ n ∈ Ioc 0 a, vmSubLog k n := by
        rw [← sum_Ioc_consecutive _ (Nat.zero_le a) (show a ≤ m' by omega)]; ring
      rw [he]
      have hm'x : (m' : ℝ) ≤ x := (Nat.cast_le.2 (show m' ≤ N by omega)).trans hNx
      have h1 := hpart x hx m' hm'x
      have h2 := hpart x hx a (hax.trans hsxx)
      refine (norm_sub_le _ _).trans ?_
      linarith
    have habel := norm_sum_mul_le_abel_aux (vmSubLog k) (fun n ↦ ((logInvPow k n : ℝ) : ℂ))
      (2 * C₁ * x * Θ) (a + 1) (N + 1) (by omega) hB
    refine habel.trans ?_
    -- the variation of the weight
    have hvar : ‖((logInvPow k (N + 1) : ℝ) : ℂ)‖ + ∑ n ∈ Ico (a + 1) (N + 1),
        ‖((logInvPow k (n + 1) : ℝ) : ℂ) - ((logInvPow k n : ℝ) : ℂ)‖ = logInvPow k (a + 1) := by
      have h1 : ∀ n ∈ Ico (a + 1) (N + 1),
          ‖((logInvPow k (n + 1) : ℝ) : ℂ) - ((logInvPow k n : ℝ) : ℂ)‖
            = -(logInvPow k (n + 1) - logInvPow k n) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (mem_Ico.1 hn).1; omega
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [logInvPow_antitone k hn2])]
      rw [sum_congr rfl h1, sum_neg_distrib,
        sum_Ico_sub (fun n ↦ logInvPow k n) (show a + 1 ≤ N + 1 by omega), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (logInvPow_nonneg _ _)]
      ring
    rw [hvar]
    -- `(log (a + 1))^{-k} ≤ 2^k L^{-k}`
    have hga : logInvPow k (a + 1) ≤ 2 ^ k / L ^ k := by
      have hlt : √x < ((a + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      have hl : L / 2 ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
        have := Real.log_le_log (by linarith) hlt.le
        rwa [Real.log_sqrt hx0.le] at this
      rw [logInvPow, ← one_div, div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos hL0 _), one_mul]
      calc L ^ k = 2 ^ k * (L / 2) ^ k := by rw [← mul_pow]; congr 1; ring
        _ ≤ 2 ^ k * Real.log ((a + 1 : ℕ) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl k) (by positivity)
    -- `Θ L^A ≤ L^k`
    have hΘL : Θ * L ^ A ≤ L ^ k := by
      have e1 : Θ = L ^ ((15 / 16 : ℝ) * (k + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
      rw [e1, ← Real.rpow_add hL0, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hLk : 0 < L ^ k := pow_pos hL0 k
    calc 2 * C₁ * x * Θ * logInvPow k (a + 1) ≤ 2 * C₁ * x * Θ * (2 ^ k / L ^ k) :=
          mul_le_mul_of_nonneg_left hga (by positivity)
      _ = 2 ^ (k + 1) * C₁ * x * (Θ / L ^ k) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (k + 1) * C₁ * x * (1 / L ^ A) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hLk hLA, one_mul]; exact hΘL
      _ = 2 ^ (k + 1) * C₁ * x / L ^ A := by ring
  calc _ ≤ K * x / L ^ A + 2 ^ (k + 1) * C₁ * x / L ^ A := add_le_add hhead htail
    _ = (K + 2 ^ (k + 1) * C₁) * x / L ^ A := by ring
