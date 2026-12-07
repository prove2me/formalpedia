-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.LPSArithmetic.right_mul_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:03.566016+00:00
-- url     : https://prove2.me/submissions/fe001372-6d00-4dd7-80a6-b5169dee1709

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Definitions.hex_f7.hex_f5.Def_QEC_Coding_BalancedProduct_LPSArithmetic
set_option autoImplicit false
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LPSArithmetic
open Matrix
variable {R : Type*} [CommRing R]
theorem solution
    (g : PGL(2, R)) (h : upperUnipotentSubgroup (R := R)) :
    g * (h : PGL(2, R)) = g ↔ h = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
