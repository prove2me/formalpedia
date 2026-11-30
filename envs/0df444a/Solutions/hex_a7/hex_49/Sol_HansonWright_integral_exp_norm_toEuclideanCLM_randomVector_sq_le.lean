-- Prove2me | solution 1 for HansonWright.integral_exp_norm_toEuclideanCLM_randomVector_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:50.698609+00:00
-- url     : https://prove2.me/submissions/1fc991a2-9b88-4f8c-8cac-bddb037573f2

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_16.hex_97.Thm_HansonWright_integral_exp_innerSL_stdGaussian
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_5f.hex_7d.Thm_HansonWright_randomVector_aemeasurable
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_bb.hex_01.Thm_HansonWright_frobeniusNorm_sq
import Theorems.hex_c4.hex_d3.Thm_HansonWright_integral_exp_quadratic_stdGaussian_le
import Theorems.hex_ef.hex_6f.Thm_HansonWright_toEuclideanCLM_adjoint
import Theorems.hex_37.hex_c2.Thm_HansonWright_frobeniusNormSq_conjTranspose
import Theorems.hex_2a.hex_dd.Thm_HansonWright_trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq
import Theorems.hex_22.hex_ef.Thm_HansonWright_eigenvalue_adjoint_comp_le_opNorm_sq
import Theorems.hex_f5.hex_ee.Thm_HansonWright_integrable_exp_quadratic_stdGaussian
import Theorems.hex_25.hex_19.Thm_HansonWright_inner_randomVector_hasSubgaussianMGF_of_iIndepFun
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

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
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K θ : ℝ} (hθ : 0 ≤ θ)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : θ * K ^ 2 * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2) ∂μ ≤
      exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let U : E →L[ℝ] E := ContinuousLinearMap.adjoint T
  let S : E →L[ℝ] E := ContinuousLinearMap.adjoint U ∘L U
  let hSpos : S.toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self U).toLinearMap
  let s : ℝ := sqrt (2 * θ)
  let f : E × Ω → ℝ := fun p => exp (s * inner ℝ (U p.1) (randomVector X p.2))
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 * θ := by
    dsimp [s]
    rw [sq_sqrt]
    nlinarith
  have hKθ_nonneg : 0 ≤ K ^ 2 * θ := mul_nonneg (sq_nonneg K) hθ
  have hUnorm : ‖U‖ = operatorNorm A := by
    dsimp [U, T, operatorNorm]
    exact ContinuousLinearMap.adjoint.norm_map _
  have hsmall_eig :
      ∀ i : Fin (Module.finrank ℝ E),
        (K ^ 2 * θ) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 ≤ 1 / 2 := by
    intro i
    have heig_le : hSpos.isSymmetric.eigenvalues rfl i ≤ ‖U‖ ^ 2 := by
      simpa [S, hSpos] using eigenvalue_adjoint_comp_le_opNorm_sq U i
    have hstep :
        (K ^ 2 * θ) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 ≤
          (K ^ 2 * θ) * ‖U‖ ^ 2 * exp 1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heig_le hKθ_nonneg) (exp_nonneg 1)
    exact hstep.trans (by
      rw [hUnorm]
      nlinarith [hsmall])
  have hsmall_eig_lt :
      ∀ i : Fin (Module.finrank ℝ E),
        (K ^ 2 * θ) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 < 1 := by
    intro i
    linarith [hsmall_eig i]
  have hquad_int :
      Integrable (fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g)) γ :=
    integrable_exp_quadratic_stdGaussian S hSpos hKθ_nonneg hsmall_eig_lt
  have hf_aesm : AEStronglyMeasurable f (γ.prod μ) := by
    have hX_aemeas : AEMeasurable (randomVector X) μ :=
      randomVector_aemeasurable fun i => (hX_subG i).aemeasurable
    have hU_aemeas :
        AEMeasurable (fun p : E × Ω => U p.1) (γ.prod μ) :=
      AEMeasurable.comp_fst (μ := γ) (ν := μ) U.continuous.aemeasurable
    have hX_prod :
        AEMeasurable (fun p : E × Ω => randomVector X p.2) (γ.prod μ) :=
      AEMeasurable.comp_snd (μ := γ) (ν := μ) hX_aemeas
    have hinner :
        AEMeasurable
          (fun p : E × Ω => inner ℝ (U p.1) (randomVector X p.2)) (γ.prod μ) := by
      exact AEMeasurable.inner hU_aemeas hX_prod
    exact ((hinner.const_mul s).exp).aestronglyMeasurable
  have hinner_bound : (fun g : E => ∫ ω, f (g, ω) ∂μ) ≤ᵐ[γ]
      fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
    filter_upwards with g
    have hlin := inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG (U g)
    have hmgf := hlin.mgf_le s
    have hnorm_sq : ‖U g‖ ^ 2 = inner ℝ (S g) g := by
      simpa [S] using ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left U g
    calc
      ∫ ω, f (g, ω) ∂μ
          = mgf (fun ω => inner ℝ (U g) (randomVector X ω)) μ s := by
            rfl
      _ ≤ exp ((K ^ 2 * ‖U g‖ ^ 2) * s ^ 2 / 2) := hmgf
      _ = exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
            rw [hs_sq, hnorm_sq]
            congr 1
            ring
  have hnorm_inner_bound : (fun g : E => ∫ ω, ‖f (g, ω)‖ ∂μ) ≤ᵐ[γ]
      fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
    filter_upwards [hinner_bound] with g hg
    have hnorm_eq : ∫ ω, ‖f (g, ω)‖ ∂μ = ∫ ω, f (g, ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [f]
      rw [abs_of_nonneg (exp_nonneg _)]
    rwa [hnorm_eq]
  have hf_int : Integrable f (γ.prod μ) := by
    rw [integrable_prod_iff hf_aesm]
    constructor
    · filter_upwards with g
      exact
        (inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG (U g)).integrable_exp_mul s
    · have hnorm_outer_bound :
          (fun g : E => ‖∫ ω, ‖f (g, ω)‖ ∂μ‖) ≤ᵐ[γ]
            fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
        filter_upwards [hnorm_inner_bound] with g hg
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact hg
        · exact integral_nonneg fun ω => norm_nonneg _
      exact Integrable.mono' hquad_int hf_aesm.norm.integral_prod_right' hnorm_outer_bound
  have hsum_eq :
      (∑ i : Fin (Module.finrank ℝ E), hSpos.isSymmetric.eigenvalues rfl i) =
        frobeniusNormSq A := by
    have htrace_eigs :
        (LinearMap.trace ℝ E) S.toLinearMap =
          ∑ i : Fin (Module.finrank ℝ E), hSpos.isSymmetric.eigenvalues rfl i := by
      simpa using hSpos.isSymmetric.trace_eq_sum_eigenvalues
        (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
    have htrace_frob :
        (LinearMap.trace ℝ E) S.toLinearMap = frobeniusNormSq A := by
      have hUeq : U = Matrix.toEuclideanCLM (𝕜 := ℝ) A.conjTranspose := by
        dsimp [U, T]
        exact toEuclideanCLM_adjoint A
      calc
        (LinearMap.trace ℝ E) S.toLinearMap
            = (LinearMap.trace ℝ E)
                ((ContinuousLinearMap.adjoint U ∘L U).toLinearMap) := by
                rfl
        _ = (LinearMap.trace ℝ E)
                ((ContinuousLinearMap.adjoint
                    (Matrix.toEuclideanCLM (𝕜 := ℝ) A.conjTranspose) ∘L
                  Matrix.toEuclideanCLM (𝕜 := ℝ) A.conjTranspose).toLinearMap) := by
                rw [hUeq]
        _ = frobeniusNormSq A.conjTranspose :=
                trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq A.conjTranspose
        _ = frobeniusNormSq A := frobeniusNormSq_conjTranspose A
    exact htrace_eigs.symm.trans htrace_frob
  have hprod_bound :
      ∫ p : E × Ω, f p ∂(γ.prod μ) ≤
        exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) := by
    calc
      ∫ p : E × Ω, f p ∂(γ.prod μ)
          = ∫ g : E, ∫ ω, f (g, ω) ∂μ ∂γ := by
              rw [integral_prod f hf_int]
      _ ≤ ∫ g : E, exp ((K ^ 2 * θ) * inner ℝ (S g) g) ∂γ := by
              exact integral_mono_ae hf_int.integral_prod_left hquad_int hinner_bound
      _ ≤ exp (2 * exp 1 ^ 2 * (K ^ 2 * θ) *
            (∑ i : Fin (Module.finrank ℝ E), hSpos.isSymmetric.eigenvalues rfl i)) :=
              integral_exp_quadratic_stdGaussian_le S hSpos hKθ_nonneg hsmall_eig
      _ = exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) := by
              rw [hsum_eq, frobeniusNorm_sq]
              congr 1
              ring
  have hleft_eq :
      ∫ ω, exp (θ * ‖T (randomVector X ω)‖ ^ 2) ∂μ =
        ∫ ω, ∫ g : E, f (g, ω) ∂γ ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    have hfg : (fun g : E => f (g, ω)) =
        fun g : E => exp (s * inner ℝ (T (randomVector X ω)) g) := by
      ext g
      dsimp [f, U]
      rw [ContinuousLinearMap.adjoint_inner_left T (randomVector X ω) g]
      rw [real_inner_comm]
    rw [hfg, integral_exp_innerSL_stdGaussian (E := E) (T (randomVector X ω)) s]
    rw [hs_sq]
    congr 1
    ring
  calc
      ∫ ω, exp (θ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2) ∂μ
          = ∫ ω, exp (θ * ‖T (randomVector X ω)‖ ^ 2) ∂μ := by rfl
      _ = ∫ ω, ∫ g : E, f (g, ω) ∂γ ∂μ := hleft_eq
      _ = ∫ q : Ω × E, f q.swap ∂(μ.prod γ) := by
          exact (integral_prod (fun q : Ω × E => f q.swap) hf_int.swap).symm
      _ ≤ exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) := by
          rw [integral_prod_swap f]
          exact hprod_bound
end HansonWright
