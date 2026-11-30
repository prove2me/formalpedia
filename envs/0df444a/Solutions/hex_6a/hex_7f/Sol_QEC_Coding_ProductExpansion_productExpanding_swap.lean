-- Prove2me | solution 1 for QEC.Coding.ProductExpansion.productExpanding_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:43:51.222939+00:00
-- url     : https://prove2.me/submissions/13a95c0b-158a-462c-95b9-854e9b7575c1

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Definitions.hex_37.hex_62.Def_QEC_Coding_ExpanderCodes_ProductExpansion
import Theorems.hex_a0.hex_17.Thm_QEC_Coding_ProductExpansion_HammingWeight_neg
import Theorems.hex_c4.hex_9e.Thm_QEC_Coding_ProductExpansion_row_transpose
import Theorems.hex_55.hex_8e.Thm_QEC_Coding_ProductExpansion_column_transpose
import Theorems.hex_56.hex_72.Thm_QEC_Coding_ProductExpansion_productKernel_transpose_iff
import Theorems.hex_e8.hex_1a.Thm_QEC_Coding_ProductExpansion_restrictedWeight_transpose
import Theorems.hex_b8.hex_dd.Thm_QEC_Coding_ProductExpansion_isDeltaMinimal_transpose_iff
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Coding.ProductExpansion.HammingWeight_neg
attribute [local simp] QEC.Coding.ProductExpansion.row_transpose
attribute [local simp] QEC.Coding.ProductExpansion.column_transpose

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProductExpansion
universe u v
variable {F : Type u} {W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype W] [Fintype R] [Fintype R']
omit [Fintype R] [Fintype R']
namespace QEC.Coding.ProductExpansion
theorem _root_.solution
    (h : Matrix R W F) (h' : Matrix R' W F)
    (s m : Nat) (beta : ℝ) :
    ProductExpanding h h' s m beta ↔ ProductExpanding h' h s m beta := by
  constructor
  · intro hExpand x hx hx0 hMinimal A B hA hB
    have hxT : ProductKernel h h' x.transpose :=
      (productKernel_transpose_iff h h' x.transpose).2 (by simpa using hx)
    have hxT0 : x.transpose ≠ 0 := by
      intro hzero
      apply hx0
      have h := congrArg Matrix.transpose hzero
      simpa using h
    have hMinimalT : IsDeltaMinimal h h'
        (beta * Fintype.card W) x.transpose :=
      (isDeltaMinimal_transpose_iff h h' _ x).2 hMinimal
    have hBound := hExpand x.transpose hxT hxT0 hMinimalT B A hB hA
    simpa only [restrictedWeight_transpose] using hBound
  · intro hExpand x hx hx0 hMinimal A B hA hB
    have hxT : ProductKernel h' h x.transpose :=
      (productKernel_transpose_iff h' h x.transpose).2 (by simpa using hx)
    have hxT0 : x.transpose ≠ 0 := by
      intro hzero
      apply hx0
      have h := congrArg Matrix.transpose hzero
      simpa using h
    have hMinimalT : IsDeltaMinimal h' h
        (beta * Fintype.card W) x.transpose :=
      (isDeltaMinimal_transpose_iff h' h _ x).2 hMinimal
    have hBound := hExpand x.transpose hxT hxT0 hMinimalT B A hB hA
    simpa only [restrictedWeight_transpose] using hBound
end QEC.Coding.ProductExpansion
