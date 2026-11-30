-- Prove2me | solution 1 for SYK.CLT.partitionFunction_im_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:43.055424+00:00
-- url     : https://prove2.me/submissions/260e5b7e-5ea2-4b54-8f05-a1dd30381c3b

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_d7.hex_45.Thm_SYK_partitionFunction_im_eq_zero
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK.CLT
theorem _root_.solution (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ)
    (g : CouplingSpace P.N P.q) :
    (partitionFunction P M (β : ℂ) g).im = 0 := by
  have hH : star ((β : ℂ) • normalizedHamiltonian P M g) =
      (β : ℂ) • normalizedHamiltonian P M g := by
    simp [normalizedHamiltonian_self_adjoint]
  have h := SYK.partitionFunction_im_eq_zero (1 : ℝ≥0) hH
  simpa [partitionFunction, normalizedTrace, SYK.partitionFunction,
    gibbsOperator, smul_smul, Complex.div_natCast_im] using
    congrArg (fun x : ℝ ↦ x / (Fintype.card d : ℝ)) h
end SYK.CLT
