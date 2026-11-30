-- Prove2me | solution 1 for OlevskiiGram.bp_induction_lhs_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:36:13.984178+00:00
-- url     : https://prove2.me/submissions/b5d12771-fb29-45c9-8508-579c198fc1b4

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    (s y : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (s i - s (m + 1)) * y i ^ 2) =
      (∑ i ∈ Finset.range m, (s i - s m) * y i ^ 2) +
        (s m - s (m + 1)) *
          (∑ i ∈ Finset.range (m + 1), y i ^ 2) := by
  rw [Finset.sum_range_succ]
  rw [show (∑ i ∈ Finset.range (m + 1), y i ^ 2) =
      (∑ i ∈ Finset.range m, y i ^ 2) + y m ^ 2 by
        rw [Finset.sum_range_succ]]
  rw [mul_add, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring
end OlevskiiGram
