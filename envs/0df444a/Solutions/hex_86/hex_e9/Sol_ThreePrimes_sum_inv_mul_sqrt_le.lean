-- Prove2me | solution 1 for ThreePrimes.sum_inv_mul_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:30.775052+00:00
-- url     : https://prove2.me/submissions/3ad9e742-6b86-48e5-b24e-edef613d80e4

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (P : ℕ) (hP : 1 ≤ P) (K : ℕ) :
    ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) ≤ 2 / Real.sqrt P := by
  rcases le_or_gt K P with hK | hK
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have key : ∀ K, P ≤ K →
      ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) ≤ 2 / Real.sqrt P - 2 / Real.sqrt K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ K hK ih =>
      rw [sum_Ioc_succ_top hK, ← sub_add_sub_cancel _ (2 / Real.sqrt K)]
      refine add_le_add ih ?_
      have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      set s := Real.sqrt K
      set u := Real.sqrt ((K + 1 : ℕ) : ℝ)
      have hs : 0 < s := Real.sqrt_pos.2 hK0
      have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 = K := Real.sq_sqrt hK0.le
      have hu2 : u ^ 2 = K + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsu : s ≤ u := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hcast : ((K + 1 : ℕ) : ℝ) = u ^ 2 := by rw [hu2]; push_cast; ring
      rw [hcast]
      have e1 : 2 / s - 2 / u = 2 / (s * u * (u + s)) := by
        field_simp
        nlinarith
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hs hu, mul_le_mul_of_nonneg_left hsu (mul_pos hs hu).le,
        mul_le_mul_of_nonneg_left hsu hu.le]
  have := key K hK.le
  have : 0 ≤ 2 / Real.sqrt K := by positivity
  linarith
