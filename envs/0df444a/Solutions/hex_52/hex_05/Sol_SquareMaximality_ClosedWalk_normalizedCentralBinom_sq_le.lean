-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.normalizedCentralBinom_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:15:11.302432+00:00
-- url     : https://prove2.me/submissions/118eafbf-9516-4459-b41f-1e3d6a525deb

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_68.hex_f5.Thm_SquareMaximality_ClosedWalk_normalizedCentralBinom_succ

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    normalizedCentralBinom n ^ 2 ≤ 1 / (n + 1 : ℝ) := by
  induction n with
  | zero => norm_num [normalizedCentralBinom, Nat.centralBinom_zero]
  | succ n ih =>
      rw [normalizedCentralBinom_succ]
      have hn : (0 : ℝ) ≤ n := by positivity
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      calc
        (((2 * n + 1 : ℝ) / (2 * (n + 1))) *
            normalizedCentralBinom n) ^ 2 ≤
            ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 *
              (1 / (n + 1 : ℝ)) := by
                rw [mul_pow]
                gcongr
        _ ≤ 1 / (n + 2 : ℝ) := by
              field_simp
              nlinarith [sq_nonneg (n : ℝ)]
        _ = 1 / ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
end SquareMaximality.ClosedWalk
