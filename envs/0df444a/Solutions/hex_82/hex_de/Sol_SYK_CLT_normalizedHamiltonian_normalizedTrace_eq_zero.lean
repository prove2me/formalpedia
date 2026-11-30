-- Prove2me | solution 1 for SYK.CLT.normalizedHamiltonian_normalizedTrace_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:36.353629+00:00
-- url     : https://prove2.me/submissions/6bc8ed33-2367-40e4-88be-5f36fe1d1e2e

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_13.hex_d2.Thm_SYK_CLT_normalizedHamiltonian_trace_eq_zero
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK.CLT
theorem _root_.solution (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g : CouplingSpace P.N P.q) :
    normalizedTrace (normalizedHamiltonian P M g) = 0 := by
  simp only [normalizedTrace, normalizedHamiltonian_trace_eq_zero, zero_div]
end SYK.CLT
