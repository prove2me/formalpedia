-- Prove2me | solution 2 for OlevskiiGram.toEuclideanLin_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:50.82561+00:00
-- url     : https://prove2.me/submissions/66b40bf7-ef10-4159-bb04-8a7b035c2aed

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
theorem solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) (i : d) :
    (A.toEuclideanLin x) i = ∑ j, A i j * x j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
