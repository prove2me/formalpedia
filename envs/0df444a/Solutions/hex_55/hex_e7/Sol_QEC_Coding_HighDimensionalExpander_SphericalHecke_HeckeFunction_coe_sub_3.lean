-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.coe_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:15.892522+00:00
-- url     : https://prove2.me/submissions/479688bf-426b-468e-a4d3-310e21fb2763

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
