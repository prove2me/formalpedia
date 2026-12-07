-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.coe_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:03.617288+00:00
-- url     : https://prove2.me/submissions/7fe30ed4-c6ec-45d2-9bb3-4b82b2ab204b

import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Mathlib.Analysis.Convolution
import Mathlib.LinearAlgebra.Basis.Basic
import Definitions.hex_98.hex_44.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHeckeAlgebra
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open MeasureTheory Set Function
open scoped LocalTopology MatrixGroups Pointwise Convolution ComplexConjugate
universe u
open QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction
theorem solution {k : Type u} [Field k] [Finite k] {d : ℕ}
    (f g : HeckeFunction k d) : ⇑(f - g) = ⇑f - ⇑g := by 
  rfl
