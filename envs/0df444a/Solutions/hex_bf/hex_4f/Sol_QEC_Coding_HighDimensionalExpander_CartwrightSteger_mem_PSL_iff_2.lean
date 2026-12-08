-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.mem_PSL_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:31:49.4571+00:00
-- url     : https://prove2.me/submissions/509983a6-6b38-4dde-b81e-d536167c9d8e

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups RatFunc
theorem solution (P : BasePrime) (r : Rank) (level : Nat)
    (g : PGL P r level) :
    g ∈ PSL P r level ↔
      ∃ s : Matrix.SpecialLinearGroup (Fin r.matrixRank)
        (ResidueField P r level), specialToProjective P r level s = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
