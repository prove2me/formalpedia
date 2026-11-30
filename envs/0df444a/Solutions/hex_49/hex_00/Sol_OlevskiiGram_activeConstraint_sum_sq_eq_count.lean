-- Prove2me | solution 1 for OlevskiiGram.activeConstraint_sum_sq_eq_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:23:15.661714+00:00
-- url     : https://prove2.me/submissions/d14b3e14-aee3-4ed1-b0cd-c01cf16ebb94

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_70.hex_fb.Thm_OlevskiiGram_mem_activeConstraintIndexSet_iff


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ) (x : n → ℝ) :
    (∑ j ∈ activeConstraintIndexSet u x, (realDot x (u j)) ^ 2) =
      (activeConstraintCount u x : ℝ) := by
  classical
  calc
    (∑ j ∈ activeConstraintIndexSet u x, (realDot x (u j)) ^ 2)
        = ∑ j ∈ activeConstraintIndexSet u x, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hactive := (mem_activeConstraintIndexSet_iff u x j).mp hj
            calc
              (realDot x (u j)) ^ 2 = |realDot x (u j)| ^ 2 := by
                rw [sq_abs]
              _ = 1 := by
                rw [hactive]
                norm_num
    _ = (activeConstraintCount u x : ℝ) := by
        simp [activeConstraintCount]
end OlevskiiGram
