-- Prove2me | solution 1 for Arxiv2507_18491.chebyshev_affine_expansion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T15:15:45.026575+00:00
-- url     : https://prove2.me/submissions/94e66176-4a17-459d-96d5-4c860974e432

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology
open Arxiv2507_18491
theorem solution (a b x : ℂ) (j : ℕ) :
    chebT j (a * x + b) = ∑ s ∈ Finset.range (j + 1), chebShiftCoeff a b j s * chebT s x := by
  have hT : ∀ (m : ℕ) (y : ℂ), chebT (m + 2) y = 2 * y * chebT (m + 1) y - chebT m y := by
    intro m y
    simp only [chebT]
    have : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    rw [this, Polynomial.Chebyshev.T_add_two]
    simp
  have hT0 : ∀ y : ℂ, chebT 0 y = 1 := by intro y; simp [chebT]
  have hT1 : ∀ y : ℂ, chebT 1 y = y := by intro y; simp [chebT]
  have hZ : ∀ n s : ℕ, n < s → chebShiftCoeff a b n s = 0 := by
    intro n s h
    rcases n with _ | _ | k
    · rw [chebShiftCoeff, if_neg (by omega)]
    · rw [chebShiftCoeff, if_neg (by omega), if_neg (by omega)]
    · rw [chebShiftCoeff]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
  have hL : ∀ (c : ℕ → ℂ) (N : ℕ), 2 * x * ∑ s ∈ Finset.range (N + 1), c s * chebT s x =
      ∑ s ∈ Finset.range (N + 2), (if s = 0 then 0 else c (s - 1)) * chebT s x +
      ∑ s ∈ Finset.range N, c (s + 1) * chebT s x + c 0 * chebT 1 x := by
    intro c N
    induction N with
    | zero => simp [Finset.sum_range_succ, hT0, hT1]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (N + 1 + 1),
        Finset.sum_range_succ _ N]
      simp only [show N + 1 + 1 - 1 = N + 1 by omega, show N + 1 + 1 ≠ 0 by omega, if_false]
      rw [hT N x]
      ring
  have hstep : ∀ n s, s < n + 3 → chebShiftCoeff a b (n + 2) s =
      a * ((if s = 0 then 0 else chebShiftCoeff a b (n + 1) (s - 1)) +
        chebShiftCoeff a b (n + 1) (s + 1) + (if s = 1 then chebShiftCoeff a b (n + 1) 0 else 0)) +
      2 * b * chebShiftCoeff a b (n + 1) s - chebShiftCoeff a b n s := by
    intro n s hs
    rw [chebShiftCoeff]
    by_cases h0 : s = 0
    · subst h0; simp
    by_cases h1 : s = 1
    · subst h1
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [chebShiftCoeff]; ring
      · simp [show n ≠ 0 by omega]; ring
    rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
    by_cases h2 : s = n + 2
    · subst h2
      rw [if_pos rfl, hZ (n + 1) (n + 2 + 1) (by omega), hZ (n + 1) (n + 2) (by omega),
        hZ n (n + 2) (by omega), show n + 2 - 1 = n + 1 by omega]
      ring
    rw [if_neg h2]
    by_cases h3 : s = n + 1
    · subst h3
      rw [if_pos rfl, hZ (n + 1) (n + 1 + 1) (by omega), hZ n (n + 1) (by omega),
        show n + 1 - 1 = n by omega]
      ring
    rw [if_neg h3, if_pos (by omega)]
    ring
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [chebShiftCoeff, hT0]
    | 1, _ => simp [chebShiftCoeff, Finset.sum_range_succ, hT0, hT1]; ring
    | n + 2, ih =>
      rw [hT, ih (n + 1) (by omega), ih n (by omega)]
      have hsum : ∑ s ∈ Finset.range (n + 2 + 1), chebShiftCoeff a b (n + 2) s * chebT s x =
          ∑ s ∈ Finset.range (n + 3), (a * ((if s = 0 then 0 else chebShiftCoeff a b (n + 1) (s - 1)) +
            chebShiftCoeff a b (n + 1) (s + 1) +
            (if s = 1 then chebShiftCoeff a b (n + 1) 0 else 0)) +
            2 * b * chebShiftCoeff a b (n + 1) s - chebShiftCoeff a b n s) * chebT s x :=
        Finset.sum_congr rfl (fun s hs => by rw [hstep n s (Finset.mem_range.1 hs)])
      have hsplit : ∑ s ∈ Finset.range (n + 3), (a * ((if s = 0 then 0 else chebShiftCoeff a b (n + 1) (s - 1)) +
            chebShiftCoeff a b (n + 1) (s + 1) +
            (if s = 1 then chebShiftCoeff a b (n + 1) 0 else 0)) +
            2 * b * chebShiftCoeff a b (n + 1) s - chebShiftCoeff a b n s) * chebT s x =
          a * ∑ s ∈ Finset.range (n + 3), (if s = 0 then 0 else chebShiftCoeff a b (n + 1) (s - 1)) * chebT s x
          + a * ∑ s ∈ Finset.range (n + 3), chebShiftCoeff a b (n + 1) (s + 1) * chebT s x
          + a * ∑ s ∈ Finset.range (n + 3), (if s = 1 then chebShiftCoeff a b (n + 1) 0 else 0) * chebT s x
          + 2 * b * ∑ s ∈ Finset.range (n + 3), chebShiftCoeff a b (n + 1) s * chebT s x
          - ∑ s ∈ Finset.range (n + 3), chebShiftCoeff a b n s * chebT s x := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro s _; ring
      have e1 : ∑ s ∈ Finset.range (n + 3), chebShiftCoeff a b (n + 1) (s + 1) * chebT s x =
          ∑ s ∈ Finset.range (n + 1), chebShiftCoeff a b (n + 1) (s + 1) * chebT s x := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hZ (n + 1) (n + 1 + 1) (by omega),
          hZ (n + 1) (n + 2 + 1) (by omega)]
        ring
      have e2 : ∑ s ∈ Finset.range (n + 3), chebShiftCoeff a b (n + 1) s * chebT s x =
          ∑ s ∈ Finset.range (n + 1 + 1), chebShiftCoeff a b (n + 1) s * chebT s x := by
        rw [Finset.sum_range_succ _ (n + 2), hZ (n + 1) (n + 2) (by omega)]
        ring
      have e3 : ∑ s ∈ Finset.range (n + 3), chebShiftCoeff a b n s * chebT s x =
          ∑ s ∈ Finset.range (n + 1), chebShiftCoeff a b n s * chebT s x := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hZ n (n + 1) (by omega),
          hZ n (n + 2) (by omega)]
        ring
      have e4 : ∑ s ∈ Finset.range (n + 3),
          (if s = 1 then chebShiftCoeff a b (n + 1) 0 else 0) * chebT s x =
          chebShiftCoeff a b (n + 1) 0 * chebT 1 x := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        simp
      have hl := hL (chebShiftCoeff a b (n + 1)) (n + 1)
      rw [hsum, hsplit, e1, e2, e3, e4]
      have hl' : 2 * x * ∑ s ∈ Finset.range (n + 1 + 1), chebShiftCoeff a b (n + 1) s * chebT s x =
          ∑ s ∈ Finset.range (n + 3), (if s = 0 then 0 else chebShiftCoeff a b (n + 1) (s - 1)) * chebT s x +
          ∑ s ∈ Finset.range (n + 1), chebShiftCoeff a b (n + 1) (s + 1) * chebT s x +
          chebShiftCoeff a b (n + 1) 0 * chebT 1 x := hl
      linear_combination a * hl'


