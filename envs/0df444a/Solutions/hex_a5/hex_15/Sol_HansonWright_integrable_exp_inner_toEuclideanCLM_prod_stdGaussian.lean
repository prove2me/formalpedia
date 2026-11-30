-- Prove2me | solution 1 for HansonWright.integrable_exp_inner_toEuclideanCLM_prod_stdGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:03.995151+00:00
-- url     : https://prove2.me/submissions/a8e14d6c-eaf3-482b-8db1-65d2feb0d619

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_22.hex_70.Thm_HansonWright_integrable_exp_innerSL_stdGaussian
import Theorems.hex_16.hex_97.Thm_HansonWright_integral_exp_innerSL_stdGaussian
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_22.hex_ef.Thm_HansonWright_eigenvalue_adjoint_comp_le_opNorm_sq
import Theorems.hex_f5.hex_ee.Thm_HansonWright_integrable_exp_quadratic_stdGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {l : ℝ}
    (hsmall : (l ^ 2 / 2) * operatorNorm A ^ 2 * exp 1 < 1) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        exp (l * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A p.1) p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S : E →L[ℝ] E := ContinuousLinearMap.adjoint T ∘L T
  let hSpos : S.toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).toLinearMap
  let f : E × E → ℝ := fun p => exp (l * inner ℝ (T p.1) p.2)
  have hf_aesm : AEStronglyMeasurable f (γ.prod γ) := by
    dsimp [f]
    fun_prop
  have hθ_nonneg : 0 ≤ l ^ 2 / 2 := by positivity
  have hsmall_eig :
      ∀ i : Fin (Module.finrank ℝ E),
        (l ^ 2 / 2) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 < 1 := by
    intro i
    have heig_le : hSpos.isSymmetric.eigenvalues rfl i ≤ ‖T‖ ^ 2 := by
      simpa [S, hSpos] using eigenvalue_adjoint_comp_le_opNorm_sq T i
    have hcoef_nonneg : 0 ≤ l ^ 2 / 2 := by positivity
    have hstep :
        (l ^ 2 / 2) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 ≤
          (l ^ 2 / 2) * ‖T‖ ^ 2 * exp 1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heig_le hcoef_nonneg) (exp_nonneg 1)
    exact lt_of_le_of_lt hstep (by simpa [operatorNorm, T] using hsmall)
  have hquad_int :
      Integrable (fun y : E => exp ((l ^ 2 / 2) * inner ℝ (S y) y)) γ :=
    integrable_exp_quadratic_stdGaussian S hSpos hθ_nonneg hsmall_eig
  rw [integrable_prod_iff hf_aesm]
  constructor
  · filter_upwards with y
    simpa [f] using integrable_exp_innerSL_stdGaussian (E := E) (T y) l
  · have houter_eq :
        (fun y : E => ∫ x : E, ‖f (y, x)‖ ∂γ) =ᵐ[γ]
          fun y : E => exp ((l ^ 2 / 2) * inner ℝ (S y) y) := by
      filter_upwards with y
      have hinner :
          ∫ x : E, ‖f (y, x)‖ ∂γ =
            ∫ x : E, exp (l * inner ℝ (T y) x) ∂γ := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [f]
        rw [abs_of_nonneg (exp_nonneg _)]
      rw [hinner, integral_exp_innerSL_stdGaussian (E := E) (T y) l]
      have hnorm_sq : ‖T y‖ ^ 2 = inner ℝ (S y) y := by
        simpa [S] using ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T y
      rw [hnorm_sq]
      ring_nf
    exact hquad_int.congr houter_eq.symm
end HansonWright
