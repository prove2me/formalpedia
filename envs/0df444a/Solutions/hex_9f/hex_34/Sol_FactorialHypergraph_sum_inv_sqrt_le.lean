-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:23:39.44403+00:00
-- url     : https://prove2.me/submissions/4de2f58a-2354-4935-813a-f2c68c9993a7

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, 1 / Real.sqrt b ≤ 2 * Real.sqrt B := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : Real.sqrt n ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
    have key : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ h2]
      have e1 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have e2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1), Real.sqrt_nonneg (n : ℝ)]
    push_cast
    push_cast at ih
    linarith
end FactorialHypergraph
