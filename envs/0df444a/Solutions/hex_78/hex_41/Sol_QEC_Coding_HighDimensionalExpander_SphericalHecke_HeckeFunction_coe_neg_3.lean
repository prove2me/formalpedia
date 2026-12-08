-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.coe_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:23.654482+00:00
-- url     : https://prove2.me/submissions/f7486279-7e99-482c-ae75-a9cbbe2cc060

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
