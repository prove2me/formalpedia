-- Prove2me | solution 1 for SYK.abs_beta_expectation_normHam_sq_le_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:34.648056+00:00
-- url     : https://prove2.me/submissions/6a2d7ad6-cfcd-4138-a66b-8cd6ea11173a

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
public import Theorems.hex_10.hex_e6.Thm_SYK_syk_sum_sq_expectation_le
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
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ)
    (V : CouplingSpace P.N P.q) :
    |(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re| ^ 2
      ≤ (((β : ℝ) * couplingScale P) ^ 2 *
        ((Nat.choose P.N (P.q - 1) : ℝ) / (P.q : ℝ))) * ‖V‖ ^ 2 := by
  set c := couplingScale P
  set S := ∑ I : InteractionIndex P.N P.q,
    V I * (expectation ρ (M.interactionOperator I)).re
  set Q := (Nat.choose P.N (P.q - 1) : ℝ) / (P.q : ℝ)
  have hlinear' :
      (expectation ρ (normalizedHamiltonian P M V)).re =
        c * ∑ I : InteractionIndex P.N P.q,
          V I * (expectation ρ (M.interactionOperator I)).re := by
    classical
    unfold normalizedHamiltonian expectation
    simp only [hamiltonian]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hlinear :
      (expectation ρ (normalizedHamiltonian P M V)).re = c * S := by
    simpa only [S] using hlinear'
  have hcs : S ^ 2 ≤
      (∑ I : InteractionIndex P.N P.q, V I ^ 2) *
        (∑ I : InteractionIndex P.N P.q,
          (expectation ρ (M.interactionOperator I)).re ^ 2) := by
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hexpect :
      (∑ I : InteractionIndex P.N P.q,
          (expectation ρ (M.interactionOperator I)).re ^ 2) ≤ Q := by
    have h := syk_sum_sq_expectation_le P.q_pos P.q_even M ρ hρ
    refine le_trans ?_ h
    exact Finset.sum_le_sum fun i _ => by
      simp [Complex.normSq, Complex.sq_norm]
      nlinarith only
  have hdot : S ^ 2 ≤ ‖V‖ ^ 2 * Q := by
    have hsum_nonneg : 0 ≤ ∑ I : InteractionIndex P.N P.q, V I ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hexpect hsum_nonneg
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt hsum_nonneg]
    exact le_trans hcs hmul
  have hscaled := mul_le_mul_of_nonneg_left hdot (sq_nonneg ((β : ℝ) * c))
  rw [hlinear, sq_abs]
  dsimp only [c, Q] at hscaled ⊢
  nlinarith only [hscaled]
end SYK
