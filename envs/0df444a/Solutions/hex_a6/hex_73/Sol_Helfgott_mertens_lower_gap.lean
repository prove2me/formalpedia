-- Prove2me | solution 1 for Helfgott.mertens_lower_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T06:01:36.513976+00:00
-- url     : https://prove2.me/submissions/c3d55d62-76d7-42b1-a6d5-77dcf9ab9680
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_86.hex_f1.Thm_Helfgott_mertens_small_cert_gap
import Theorems.hex_35.hex_1c.Thm_Helfgott_mertens_large_cert_gap
open Finset
open scoped ArithmeticFunction.vonMangoldt


namespace HelfgottMertens

theorem log32 : Real.log (3 / √(2 : ℝ)) = Real.log 3 - Real.log 2 / 2 := by
  rw [Real.log_div (by norm_num) (by positivity), Real.log_sqrt (by norm_num)]

theorem log_le_log_floor_succ {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one x
  exact Real.log_le_log hxpos hlt.le

end HelfgottMertens

open HelfgottMertens

theorem solution (x : ℝ) (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
  set N : ℕ := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.le_floor (by exact_mod_cast hx)
  have hlog : Real.log x ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    simpa [hN] using (log_le_log_floor_succ hx)
  push_cast at hlog
  by_cases hNle2 : N ≤ 2
  · interval_cases N
    · have hxlt2 : x < 2 := by
        have ht := Nat.lt_floor_add_one x
        rw [← hN] at ht
        norm_num at ht ⊢
        exact ht
      have hxpos : 0 < x := by linarith
      have hxle : x ≤ 3 / √(2 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hlogx : Real.log x ≤ Real.log (3 / √(2 : ℝ)) := Real.log_le_log hxpos hxle
      simp [ArithmeticFunction.vonMangoldt_apply_one]
      linarith
    · have hxlt3 : x < 3 := by
        have ht := Nat.lt_floor_add_one x
        rw [← hN] at ht
        norm_num at ht ⊢
        exact ht
      have hxpos : 0 < x := by linarith
      have hlogx : Real.log x ≤ Real.log 3 := Real.log_le_log hxpos hxlt3.le
      have hs : ∑ n ∈ Icc 1 2, (ArithmeticFunction.vonMangoldt n : ℝ) / n = Real.log 2 / 2 := by
        rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by rfl, sum_pair (by norm_num),
          ArithmeticFunction.vonMangoldt_apply_one,
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        push_cast
        ring
      rw [hs, log32]
      linarith
  · have hN3 : 3 ≤ N := by omega
    by_cases hNle : N ≤ 10 ^ 4
    · have hc := Helfgott.mertens_small_cert_gap hN3 hNle
      linarith
    · have hcgt : 10 ^ 4 < N := by omega
      have hc := Helfgott.mertens_large_cert_gap hcgt
      linarith
