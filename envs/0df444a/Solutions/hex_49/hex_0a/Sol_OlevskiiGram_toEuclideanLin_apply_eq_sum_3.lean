-- Prove2me | solution 3 for OlevskiiGram.toEuclideanLin_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:35.955333+00:00
-- url     : https://prove2.me/submissions/815d9a32-2662-4c32-a0a2-24f692008f73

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold A.toEuclideanLin; first | rfl | ring | abel | norm_num | simp_all | grind)
