-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.summable_catalanMagnitudes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:48.703856+00:00
-- url     : https://prove2.me/submissions/5748a1ad-fc17-4418-a410-5ce301ffd882

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution :
    Summable (fun n : ℕ => 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    exact (summable_nat_add_iff 1).2 hp
  apply hshift.of_nonneg_of_le
  · intro n
    positivity
  · intro n
    norm_num [Nat.cast_add, Nat.cast_mul]
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    gcongr
    nlinarith
end SquareMaximality.Rectangle.Entropy
