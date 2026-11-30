-- Prove2me | solution 1 for OlevskiiGram.toEuclideanLin_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:02:05.044172+00:00
-- url     : https://prove2.me/submissions/898420b3-e467-4ce7-9be0-ef51f4065f84

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) (i : d) :
    (A.toEuclideanLin x) i = ∑ j, A i j * x j := by
  have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) A x) i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h ⊢
end OlevskiiGram
