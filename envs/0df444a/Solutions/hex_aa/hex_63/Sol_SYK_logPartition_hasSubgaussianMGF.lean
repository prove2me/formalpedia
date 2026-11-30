-- Prove2me | solution 1 for SYK.logPartition_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:15:08.97935+00:00
-- url     : https://prove2.me/submissions/851d65f3-04a1-442d-ac0d-cebf080ef639

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
public import Theorems.hex_3b.hex_17.Thm_SYK_logPartition_lipschitz
public import Theorems.hex_4c.hex_40.Thm_SYK_GaussianConcentration_product_standardGaussian_hasSubgaussianMGF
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
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    HasSubgaussianMGF
      (fun J => logPartition P β M J -
        ∫ K, logPartition P β M K ∂standardGaussianMeasure P.N P.q)
      (Real.toNNReal ((β : ℝ) ^ 2 / (P.q : ℝ)))
      (standardGaussianMeasure P.N P.q) := by
  have hsq : (|(β : ℝ)| / Real.sqrt (P.q : ℝ)) ^ 2 =
      (β : ℝ) ^ 2 / (P.q : ℝ) := by
    rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := product_standardGaussian_hasSubgaussianMGF
    (logPartition P β M) (|(β : ℝ)| / Real.sqrt (P.q : ℝ))
    (by positivity) (logPartition_lipschitz P β M)
  simpa only [standardGaussianMeasure_eq_onEuclidean, hsq] using h
end SYK
