-- Prove2me | solution 1 for ThreePrimes.prod_one_sub_inv_sq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:30.525268+00:00
-- url     : https://prove2.me/submissions/018a373a-5544-4ba1-9828-17779b57da37

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) = ((K : ℝ) + 1) / (2 * K) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    push_cast
    have h1 : (1 : ℝ) - 1 / ((K : ℝ) + 1) ^ 2 = K * (K + 2) / (K + 1) ^ 2 := by
      field_simp; ring
    rw [h1]
    field_simp
    ring
