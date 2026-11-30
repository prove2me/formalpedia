-- Prove2me | solution 1 for OAI.CubicJacobiGlobal.symbol_one_numerator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T00:36:11.969225+00:00
-- url     : https://prove2.me/submissions/17df8836-02eb-40dd-ada7-f29913273938

import Definitions.hex_a3.hex_8d.Def_OAI_NumberTheory_DirichletL_Reciprocity_CubicJacobi
import Definitions.hex_cb.hex_dd.Def_OAI_NumberTheory_DirichletL_GaussSum_ReflectionBrackets
import Definitions.hex_bf.hex_5d.Def_OAI_NumberTheory_DirichletL_Reciprocity_RamifiedSymbol
import Theorems.hex_71.hex_33.Thm_OAI_CubicJacobiGlobal_primary_ne_zero
import Theorems.hex_71.hex_43.Thm_OAI_CompletedGauss_primaryGenerator_span
import Theorems.hex_23.hex_a3.Thm_OAI_CubicJacobiGlobal_idealSymbol_map_one


set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators Classical
open OAI.CubicJacobiGlobal
open ActualEisensteinCubic CompletedGauss CubicRamified
namespace OAI.CubicJacobiGlobal
theorem _root_.solution (a : O) (ha : lambda ^ 2 ∣ a-1) : symbol 1 a = 1 := by
  apply idealSymbol_map_one
  rw [primaryGenerator_span a (primary_ne_zero a ha) ha]
  exact primary_ne_zero a ha
end OAI.CubicJacobiGlobal
