-- Prove2me | solution 1 for OlevskiiGram.weightedSquareSum_bpPhiWeights_extendByZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:34:25.599137+00:00
-- url     : https://prove2.me/submissions/5407559d-7537-4b9a-9d07-0e7a7448e4a8

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_23.hex_db.Thm_OlevskiiGram_weightedSquareSum_bpPhiWeights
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
    (s : ℕ → ℝ) (m : ℕ) (x : Fin m → ℝ) :
    weightedSquareSum (bpPhiWeights s m) (extendByZero x) =
      ∑ i : Fin m, (s i - s m) * x i ^ 2 := by
  rw [weightedSquareSum_bpPhiWeights]
  simp
end OlevskiiGram
