-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.coe_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:57.299748+00:00
-- url     : https://prove2.me/submissions/f1ed0717-b9c7-42c4-bcd6-a68540fedf07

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
    (f : HeckeFunction k d) : ⇑(-f) = -⇑f := by 
  rfl
