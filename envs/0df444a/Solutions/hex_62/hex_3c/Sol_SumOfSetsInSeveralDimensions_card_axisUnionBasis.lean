-- Prove2me | solution 1 for SumOfSetsInSeveralDimensions.card_axisUnionBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:09:52.474549+00:00
-- url     : https://prove2.me/submissions/9a2286d5-8c3b-426e-ab9c-aa65b19ce19a

module
public import Definitions.hex_a8.hex_5a.Def_SumOfSetsInSeveralDimensions_AffineDim
public import Definitions.hex_6f.hex_6a.Def_SumOfSetsInSeveralDimensions_LowerBoundFunction
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Linarith
public import Definitions.hex_40.hex_31.Def_SumOfSetsInSeveralDimensions_AffineDimSumset
public import Definitions.hex_11.hex_d2.Def_SumOfSetsInSeveralDimensions_LowerBound
public import Definitions.hex_1a.hex_b2.Def_SumOfSetsInSeveralDimensions_LowerBoundValues
public import Definitions.hex_6d.hex_a3.Def_SumOfSetsInSeveralDimensions_Construction
public import Theorems.hex_74.hex_42.Thm_SumOfSetsInSeveralDimensions_card_axisPoints
public import Theorems.hex_aa.hex_b9.Thm_SumOfSetsInSeveralDimensions_card_unitVectors
public import Theorems.hex_5b.hex_81.Thm_SumOfSetsInSeveralDimensions_disjoint_axisPoints_unitVectors

set_option autoImplicit true
@[expose] public section
public section
open SumOfSetsInSeveralDimensions
open Finset
open scoped Pointwise
variable {e : ℕ}
namespace SumOfSetsInSeveralDimensions
theorem _root_.solution (k : ℕ) {c : ℕ} (hc : c ≤ e) : #(axisUnionBasis e k c) = k + 1 + c := by
  rw [axisUnionBasis, card_union_of_disjoint (disjoint_axisPoints_unitVectors k c),
    card_axisPoints, card_unitVectors hc]
end SumOfSetsInSeveralDimensions
