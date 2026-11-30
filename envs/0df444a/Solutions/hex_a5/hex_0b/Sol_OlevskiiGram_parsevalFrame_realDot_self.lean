-- Prove2me | solution 1 for OlevskiiGram.parsevalFrame_realDot_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:22:48.958953+00:00
-- url     : https://prove2.me/submissions/efc613d0-ea4b-4a3f-ae44-ac74208d9c65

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
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (x : n → ℝ) :
    realDot x x = ∑ j, (realDot x (u j)) ^ 2 := by
  calc
    realDot x x
        = ∑ i, x i * x i := by
          rfl
    _ = ∑ i, x i * (∑ j, realDot x (u j) * u j i) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [hparseval x i]
    _ = ∑ i, ∑ j, x i * (realDot x (u j) * u j i) := by
          simp [Finset.mul_sum]
    _ = ∑ j, ∑ i, x i * (realDot x (u j) * u j i) := by
          rw [Finset.sum_comm]
    _ = ∑ j, realDot x (u j) * realDot x (u j) := by
          apply Finset.sum_congr rfl
          intro j _hj
          simp [realDot, Finset.mul_sum, mul_comm, mul_left_comm]
    _ = ∑ j, (realDot x (u j)) ^ 2 := by
          simp [pow_two]
end OlevskiiGram
