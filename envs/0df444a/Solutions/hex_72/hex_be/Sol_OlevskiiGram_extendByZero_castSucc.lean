-- Prove2me | solution 1 for OlevskiiGram.extendByZero_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:37:58.525745+00:00
-- url     : https://prove2.me/submissions/10410d62-a0cb-48fd-92d7-ac68cd1cc01f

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
theorem _root_.solution {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    extendByZero x i.castSucc = x i := by
  simp [extendByZero]
end OlevskiiGram
