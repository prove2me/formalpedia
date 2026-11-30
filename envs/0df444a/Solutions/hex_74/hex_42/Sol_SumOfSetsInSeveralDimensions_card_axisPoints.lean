-- Prove2me | solution 1 for SumOfSetsInSeveralDimensions.card_axisPoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:07:21.547978+00:00
-- url     : https://prove2.me/submissions/95ad71e6-198c-4c45-9a46-350bb597aafb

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
public import Theorems.hex_65.hex_66.Thm_Finset_affineDim_empty
public import Theorems.hex_37.hex_8d.Thm_Finset_affineDim_singleton
public import Theorems.hex_54.hex_1b.Thm_Finset_affineDim_vadd_finset
attribute [local simp] Finset.affineDim_empty
attribute [local simp] Finset.affineDim_singleton
attribute [local simp] Finset.affineDim_vadd_finset



set_option autoImplicit true
@[expose] public section
public section
open SumOfSetsInSeveralDimensions
open Finset
open scoped Pointwise
variable {e : ℕ}
namespace SumOfSetsInSeveralDimensions
theorem _root_.solution (e k : ℕ) : #(axisPoints e k) = k + 1 := by
  rw [axisPoints, card_image_of_injective, card_range]
  intro a b h
  simpa using congr_fun h 0
end SumOfSetsInSeveralDimensions
