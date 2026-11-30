-- Prove2me | solution 1 for FactorialHypergraph.sum_log_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:47:32.961914+00:00
-- url     : https://prove2.me/submissions/07a37b92-8e79-4b69-b635-dc4597aa7ba0

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    (N : ℝ) * Real.log N - N ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num
    · have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hlog : Real.log ((N : ℝ) + 1) - Real.log N ≤ 1 / (N : ℝ) := by
        have h := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < ((N : ℝ) + 1) / (N : ℝ) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have h2 : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by field_simp; ring
        rw [h2] at h
        exact h
      have hmul : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N) ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_left hlog hN0.le
        rwa [mul_one_div, div_self hN0.ne'] at h3
      have hstep : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - ((N : ℝ) + 1)
          ≤ ((N : ℝ) * Real.log N - N) + Real.log ((N : ℝ) + 1) := by nlinarith
      calc ((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)
          = ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - ((N : ℝ) + 1) := by push_cast; ring
        _ ≤ ((N : ℝ) * Real.log N - N) + Real.log ((N : ℝ) + 1) := hstep
        _ ≤ (∑ n ∈ Finset.Icc 1 N, Real.log n) + Real.log ((N + 1 : ℕ) : ℝ) := by
            push_cast; linarith
end FactorialHypergraph
