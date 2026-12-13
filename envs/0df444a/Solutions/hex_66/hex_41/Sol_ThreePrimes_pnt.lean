-- Prove2me | solution 1 for ThreePrimes.pnt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:32:59.896227+00:00
-- url     : https://prove2.me/submissions/3c0d802c-e25e-4b97-8ee1-c1d1a2f06129

import Mathlib
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_b6.hex_34.Thm_ThreePrimes_exists_norm_sum_vmSub_le

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
theorem solution : PNTStatement := by
  intro A hA
  obtain ⟨C, hC, h⟩ := exists_norm_sum_vmSub_le hA
  obtain ⟨K₂, hK₂, hp⟩ := exists_polylog_le_rpow (B := A) (δ := 1) hA one_pos
  refine ⟨C + K₂ + 2, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  set N : ℕ := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hpsi : Chebyshev.psi x = ∑ n ∈ Ioc 0 N, Λ n := rfl
  rcases le_or_gt (Real.exp 1) x with hxe | hxe
  · have h1 := h x hxe
    have e : ∑ n ∈ Ioc 0 N, ((Λ n : ℂ) - 1) = ((Chebyshev.psi x - N : ℝ) : ℂ) := by
      rw [hpsi, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : |(N : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 : 1 ≤ K₂ * x / L ^ A := by
      have := hp x (by linarith)
      rw [Real.rpow_one] at this
      rw [le_div_iff₀ hLA, one_mul]
      exact (Real.rpow_le_rpow hL0.le (by linarith) hA.le).trans this
    have h4 : 0 ≤ x / L ^ A := by positivity
    calc |Chebyshev.psi x - x| = |(Chebyshev.psi x - N) + (N - x)| := by ring_nf
      _ ≤ |Chebyshev.psi x - N| + |(N : ℝ) - x| := abs_add_le _ _
      _ ≤ C * x / L ^ A + K₂ * x / L ^ A := by linarith
      _ ≤ (C + K₂ + 2) * x / L ^ A := by
          rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]; nlinarith
  · have hL1 : L < 1 := by
      rw [hL, ← Real.log_exp 1]; exact Real.log_lt_log hx0 hxe
    have hLA1 : L ^ A ≤ 1 := Real.rpow_le_one hL0.le hL1.le hA.le
    have hpsi0 : 0 ≤ Chebyshev.psi x :=
      sum_nonneg fun n _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hpsix : Chebyshev.psi x ≤ x := by
      rw [hpsi]
      have : ∀ n ∈ Ioc 0 N, Λ n ≤ 1 := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.1 hn).1
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.2 (mem_Ioc.1 hn).2).trans hNx
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by linarith) hnx).trans hL1.le)
      refine (sum_le_sum this).trans ?_
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]; exact hNx
    have h1 : x ≤ x / L ^ A := by rw [le_div_iff₀ hLA]; nlinarith
    have h2 : |Chebyshev.psi x - x| ≤ 2 * x := by rw [abs_le]; constructor <;> linarith
    have h4 : 0 ≤ x / L ^ A := by positivity
    calc |Chebyshev.psi x - x| ≤ 2 * (x / L ^ A) := by linarith
      _ ≤ (C + K₂ + 2) * (x / L ^ A) := by nlinarith
      _ = (C + K₂ + 2) * x / L ^ A := by ring
