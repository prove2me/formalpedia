-- Prove2me | solution 1 for FunctionalInequalities.KLS.BKL.Localization.continuous_generator_of_contDiff_three_readable
-- status  : ACCEPTED   (prove)
-- author  : @Lazyfill
-- created : 2026-10-26T14:28:36.305256+00:00
-- url     : https://prove2.me/submissions/99ad40ba-3d90-4a58-9fe9-4d02d8727fbe

import Definitions.hex_e9.hex_64.Def_KLSModular_FunctionalInequalities_Probability_Posterior_CompactPrior
import Definitions.hex_50.hex_18.Def_KLSModular_FunctionalInequalities_Probability_Posterior_CompactQuadratic
import Definitions.hex_54.hex_1d.Def_KLSModular_FunctionalInequalities_Probability_Covariance_Intrinsic
import Definitions.hex_24.hex_c7.Def_KLSModular_FunctionalInequalities_Analysis_Operator_Positive
import Definitions.hex_11.hex_f9.Def_KLSModular_FunctionalInequalities_Probability_Covariance_Positivity
import Definitions.hex_49.hex_c9.Def_KLSModular_FunctionalInequalities_Probability_Transport
import Definitions.hex_38.hex_dd.Def_KLSModular_FunctionalInequalities_Probability_Posterior_CompactDomain
import Definitions.hex_0d.hex_f8.Def_KLSModular_FunctionalInequalities_KLS_IsotropicSupport
import Definitions.hex_cf.hex_6f.Def_KLSModular_FunctionalInequalities_KLS_BKL_Posterior_Covariance
import Definitions.hex_d3.hex_a1.Def_KLSModular_FunctionalInequalities_KLS_BKL_Posterior_Regularity
import Definitions.hex_d4.hex_04.Def_KLSModular_FunctionalInequalities_KLS_BKL_Localization_Coefficients
import Definitions.hex_a5.hex_95.Def_KLSModular_FunctionalInequalities_KLS_BKL_Localization_Energy_Regularity
import Theorems.hex_5a.hex_f5.Thm_FunctionalInequalities_Covariance_inner_operator_self_pos_of_affineSupport_eq_top_readable
import Theorems.hex_aa.hex_73.Thm_FunctionalInequalities_KLS_BKL_Localization_locallyLipschitz_noise_readable
import Theorems.hex_31.hex_53.Thm_FunctionalInequalities_KLS_Isotropic_locallyLipschitz_inverseSqrt_covariance_joint_readable
import Theorems.hex_a5.hex_2d.Thm_FunctionalInequalities_Probability_Posterior_contDiff_posteriorCovariance_joint_readable
import Theorems.hex_74.hex_84.Thm_FunctionalInequalities_Probability_Posterior_contDiff_posteriorMean_joint_readable

section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace
section
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω]
/-- A measurable statistic bounded on the support is in `L²` of the tilt. -/
theorem FunctionalInequalities.Probability.Posterior.memLp_two_tilted_of_compact (μ : ProbabilityMeasure Ω) (hc : IsCompact (μ : Measure Ω).support)
    {φ f : Ω → ℝ} (hφ : Continuous φ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ x ∈ (μ : Measure Ω).support, ‖f x‖ ≤ C) :
    MemLp f 2 ((μ : Measure Ω).tilted φ) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  apply (integrable_tilted_iff (integrable_exp_of_compact μ hc hφ) (fun x => f x ^ 2)).mpr
  have hd : Integrable (fun x => Real.exp (φ x) * f x ^ 2) (μ : Measure Ω) := by
    apply integrable_exp_mul_of_compact μ hc hφ (hf.pow_const 2) (C := C ^ 2) (sq_nonneg C)
    intro x hx
    rw [norm_pow]
    have hB : 0 ≤ C := (norm_nonneg (f x)).trans (hb x hx)
    exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hb x hx)
  simpa only [smul_eq_mul] using hd
end
end
end

section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
/-- Continuous statistics are in `L²` of every posterior of a compactly supported prior. -/
theorem FunctionalInequalities.Probability.Posterior.memLp_two_tilted_quadraticExponent_of_compact (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) :
    MemLp f 2 ((μ : Measure E).tilted (quadraticExponent c Q)) := by
  obtain ⟨C, _hC, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  have hφ : Continuous (quadraticExponent c Q) := by unfold quadraticExponent; fun_prop
  exact memLp_two_tilted_of_compact μ hc hφ hf.measurable hb
end
end
end

section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable [SecondCountableTopology E] [FiniteDimensional ℝ E]
section
omit [BorelSpace E] in
/-- The barycenter of a probability law with finite second moment lies in its affine support. -/
theorem FunctionalInequalities.Probability.integral_id_mem_affineSupport (μ : ProbabilityMeasure E)
    (hμ : MemLp id 2 (μ : Measure E)) : (∫ x, x ∂(μ : Measure E)) ∈ affineSupport μ :=
  (affineSupport μ).convex.integral_mem (isClosed_affineSupport μ) (ae_mem_affineSupport μ)
    (hμ.integrable (by norm_num))
end
section
open FunctionalInequalities.Probability
/-- The ambient covariance operator annihilates the orthogonal complement of the direction of the
affine support. -/
theorem FunctionalInequalities.Covariance.operator_apply_eq_zero_of_mem_orthogonal (μ : ProbabilityMeasure E)
    (hμ : MemLp id 2 (μ : Measure E)) {w : E} (hw : w ∈ (affineSupport μ).directionᗮ) :
    operator (μ : Measure E) w = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [operator_inner, inner_zero_left, covarianceBilin_apply hμ]
  have hm : (∫ x, id x ∂(μ : Measure E)) ∈ affineSupport μ := integral_id_mem_affineSupport μ hμ
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_mem_affineSupport μ] with z hz
  have hdir : z - ∫ x, id x ∂(μ : Measure E) ∈ (affineSupport μ).direction :=
    AffineSubspace.vsub_mem_direction hz hm
  show inner ℝ w (z - ∫ x, id x ∂(μ : Measure E)) * inner ℝ y (z - ∫ x, id x ∂(μ : Measure E)) = 0
  rw [Submodule.inner_left_of_mem_orthogonal hdir hw, zero_mul]
end
end
end

section
open scoped RealInnerProductSpace
section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- A strictly positive operator (`⟪T v, v⟫ > 0` for `v ≠ 0`) on a finite-dimensional space is a unit. -/
theorem FunctionalInequalities.Analysis.isUnit_of_inner_self_pos (T : E →L[ℝ] E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪T v, v⟫) : IsUnit T := by
  apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
  apply (LinearMap.isUnit_iff_ker_eq_bot T.toLinearMap).mpr
  apply bot_unique
  intro v hv
  have hv' : T v = 0 := hv
  change v = 0
  by_contra hne
  have hp := hpos v hne
  rw [hv', inner_zero_left] at hp
  exact (lt_irrefl 0) hp
end FiniteDimensional
end

section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- An injective covariance operator forces full affine support. -/
theorem FunctionalInequalities.Probability.affineSupport_eq_top_of_covariance_injective (μ : ProbabilityMeasure E)
    (h2 : MemLp id 2 (μ : Measure E)) (hinj : Function.Injective (Covariance.operator (μ : Measure E))) :
    Probability.affineSupport μ = ⊤ := by
  have hperp : (Probability.affineSupport μ).directionᗮ = ⊥ := by
    apply bot_unique
    intro w hw
    have h := Covariance.operator_apply_eq_zero_of_mem_orthogonal μ h2 hw
    have hz : w = 0 := hinj (h.trans (map_zero _).symm)
    simpa only [Submodule.mem_bot] using hz
  have hdir : (Probability.affineSupport μ).direction = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hperp
  have hne : (Probability.affineSupport μ : Set E).Nonempty :=
    ⟨Probability.origin μ, (Probability.origin μ).property⟩
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp hdir
end
end

section
noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
section
universe u v
section TiltAbsoluteContinuity
variable {Ω : Type*} [MeasurableSpace Ω]
/-- A normalized tilt has the same topological support as the base law. -/
theorem FunctionalInequalities.Probability.support_tilted_eq [TopologicalSpace Ω] (μ : Measure Ω) {φ : Ω → ℝ}
    (hi : Integrable (fun x => Real.exp (φ x)) μ) : (μ.tilted φ).support = μ.support :=
  Set.Subset.antisymm (tilted_absolutelyContinuous μ φ).support_mono
    (absolutelyContinuous_tilted hi).support_mono
end TiltAbsoluteContinuity
end
end
end

section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The posterior has the same support as the prior. -/
theorem FunctionalInequalities.Probability.Posterior.compactPosterior_support (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E) :
    (compactPosterior μ hc c Q : Measure E).support = (μ : Measure E).support := by
  exact Probability.support_tilted_eq _ (integrable_exp_of_compact μ hc (by unfold quadraticExponent; fun_prop))
/-- The posterior has the same affine support as the prior. -/
theorem FunctionalInequalities.Probability.Posterior.compactPosterior_affineSupport (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E) :
    Probability.affineSupport (compactPosterior μ hc c Q) = Probability.affineSupport μ := by
  unfold Probability.affineSupport
  rw [compactPosterior_support]
/-- The posterior has finite second moment. -/
theorem FunctionalInequalities.Probability.Posterior.compactPosterior_memLp_id_two (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E) :
    MemLp id 2 (compactPosterior μ hc c Q : Measure E) := by
  change MemLp id 2 ((μ : Measure E).tilted (quadraticExponent c Q))
  have hn : MemLp (fun x : E => ‖x‖) 2 ((μ : Measure E).tilted (quadraticExponent c Q)) :=
    memLp_two_tilted_quadraticExponent_of_compact μ hc c Q continuous_norm
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  exact (memLp_two_iff_integrable_sq hn.aestronglyMeasurable).1 hn
/-- For a prior with full affine support every posterior has strictly positive covariance. -/
theorem FunctionalInequalities.Probability.Posterior.compactPosterior_covariance_pos_of_affineSupport_eq_top (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (hfull : Probability.affineSupport μ = ⊤)
    (c : E) (Q : E →L[ℝ] E) {v : E} (hv : v ≠ 0) :
    0 < ⟪Covariance.operator (compactPosterior μ hc c Q : Measure E) v, v⟫ := by
  apply Covariance.inner_operator_self_pos_of_affineSupport_eq_top_readable (compactPosterior μ hc c Q)
    (compactPosterior_memLp_id_two μ hc c Q) ?_ hv
  rw [compactPosterior_affineSupport, hfull]
end
end
end

section
open MeasureTheory
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- An isotropic law has full affine support. -/
theorem FunctionalInequalities.KLS.Isotropic.affineSupport_eq_top {μ : ProbabilityMeasure E} (hiso : KLS.Isotropic μ) :
    Probability.affineSupport μ = ⊤ := by
  apply Probability.affineSupport_eq_top_of_covariance_injective μ hiso.memLp_two
  rw [hiso.covariance_identity]
  exact fun _ _ h => h
end
end

section
noncomputable section
open MeasureTheory
open FunctionalInequalities.Probability.Posterior FunctionalInequalities.Analysis
open scoped RealInnerProductSpace ContDiff
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- For a compactly supported isotropic prior every posterior has strictly positive covariance. -/
theorem FunctionalInequalities.KLS.Isotropic.compactPosterior_covariance_pos (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (hiso : KLS.Isotropic μ)
    (c : E) (Q : E →L[ℝ] E) {v : E} (hv : v ≠ 0) :
    0 < ⟪Covariance.operator (compactPosterior μ hc c Q : Measure E) v, v⟫ :=
  compactPosterior_covariance_pos_of_affineSupport_eq_top μ hc (hiso.affineSupport_eq_top) c Q hv
/-- The posterior covariance is a unit. -/
theorem FunctionalInequalities.KLS.Isotropic.compactPosterior_covariance_isUnit (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (hiso : KLS.Isotropic μ) (c : E) (Q : E →L[ℝ] E) :
    IsUnit (Covariance.operator (compactPosterior μ hc c Q : Measure E)) :=
  Analysis.isUnit_of_inner_self_pos _ (fun _ hv => Isotropic.compactPosterior_covariance_pos μ hc hiso c Q hv)
variable {ι : Type*} [Fintype ι]
end
end
end

section
noncomputable section
open MeasureTheory
open FunctionalInequalities.Probability.Posterior FunctionalInequalities.Analysis
open scoped RealInnerProductSpace ContDiff
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
section JointCoefficients
/-- **Joint smoothness of the rate** `A⁻¹ = Cov(μ_{c,Q})⁻¹` of (67): isotropy makes the posterior covariance a
unit at every finite `(c, Q)`, and the Banach-algebra inverse is analytic there. -/
theorem FunctionalInequalities.KLS.Isotropic.contDiff_ringInverse_covariance_joint (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (hiso : KLS.Isotropic μ) :
    ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) =>
      Ring.inverse (Covariance.operator (compactPosterior μ hc p.1 p.2 : Measure E))) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hs := (contDiff_posteriorCovariance_joint_readable μ hc).contDiffAt (x := p)
  obtain ⟨u, hu⟩ := Isotropic.compactPosterior_covariance_isUnit μ hc hiso p.1 p.2
  have hi : ContDiffAt ℝ ∞ Ring.inverse
      (Covariance.operator (compactPosterior μ hc p.1 p.2 : Measure E)) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hi.comp p hs
/-- **Joint smoothness of the drift** `A⁻¹ a` of (67). -/
theorem FunctionalInequalities.KLS.Isotropic.contDiff_covarianceDrift_joint (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (hiso : KLS.Isotropic μ) :
    ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) =>
      Ring.inverse (Covariance.operator (compactPosterior μ hc p.1 p.2 : Measure E))
        (posteriorMean μ p.1 p.2)) :=
  (Isotropic.contDiff_ringInverse_covariance_joint μ hc hiso).clm_apply
    (contDiff_posteriorMean_joint_readable μ hc)
/-- **Coefficient regularity of (67)** (BKL p. 19): the coefficient map `(c, Q) ↦ (A^{-1/2}, A⁻¹ a, A⁻¹)` of the
localization equations, built from `compactPosterior`, is locally Lipschitz on all of `E × (E →L[ℝ] E)` for a
compactly supported isotropic prior (all finite `(c, Q)`, including `Q = 0`, non-symmetric `Q` and dimension
zero). Deterministic: no process, strong solution or non-explosion statement. -/
theorem FunctionalInequalities.KLS.Isotropic.locallyLipschitz_coefficients67 (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (hiso : KLS.Isotropic μ) :
    LocallyLipschitz (fun p : E × (E →L[ℝ] E) =>
      (inverseSqrt (Covariance.operator (compactPosterior μ hc p.1 p.2 : Measure E)),
       (Ring.inverse (Covariance.operator (compactPosterior μ hc p.1 p.2 : Measure E))
         (posteriorMean μ p.1 p.2),
        Ring.inverse (Covariance.operator (compactPosterior μ hc p.1 p.2 : Measure E))))) :=
  (Isotropic.locallyLipschitz_inverseSqrt_covariance_joint_readable μ hc hiso).prodMk
    (((Isotropic.contDiff_covarianceDrift_joint μ hc hiso).of_le (by simp)).locallyLipschitz.prodMk
      ((Isotropic.contDiff_ringInverse_covariance_joint μ hc hiso).of_le (by simp)).locallyLipschitz)
end JointCoefficients
end
end
end

section
noncomputable section
open MeasureTheory
open scoped NNReal RealInnerProductSpace
open FunctionalInequalities.Probability.Posterior FunctionalInequalities.Analysis
  FunctionalInequalities.Probability.Diffusion
section
variable {n : ℕ} (μ : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
  (hc : IsCompact (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).support)
/-- The drift of (67) is locally Lipschitz. -/
theorem FunctionalInequalities.KLS.BKL.Localization.locallyLipschitz_drift (hiso : KLS.Isotropic μ) : LocallyLipschitz (drift μ hc) := by
  have h := (LipschitzWith.prod_snd.locallyLipschitz).comp
    (Isotropic.locallyLipschitz_coefficients67 μ hc hiso)
  show LocallyLipschitz (fun p : Param n => drift μ hc p)
  simpa only [Function.comp_def, drift, cov] using h
end
end
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open FunctionalInequalities.Probability.Posterior FunctionalInequalities.Analysis
  FunctionalInequalities.Analysis.BakryEmery FunctionalInequalities.Probability.Diffusion
variable {n : ℕ} (μ : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
  (hc : IsCompact (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).support)
/-- The generator of a `C³` function is continuous (continuous coefficients). -/
theorem solution (hiso : FunctionalInequalities.KLS.Isotropic μ) {F : FunctionalInequalities.KLS.BKL.Localization.Param n → ℝ}
    (hF : ContDiff ℝ 3 F) : Continuous (FunctionalInequalities.KLS.BKL.Localization.generator μ hc F) := by
  have hdrift : Continuous (FunctionalInequalities.KLS.BKL.Localization.drift μ hc) :=
    (FunctionalInequalities.KLS.BKL.Localization.locallyLipschitz_drift μ hc hiso).continuous
  have hfirst : Continuous (fun q => fderiv ℝ F q (FunctionalInequalities.KLS.BKL.Localization.drift μ hc q)) := by
    have h :=
      hF.continuous_fderiv_apply (by norm_num :
        (3 : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk hdrift)
  have hsecond (k : Fin n) :
      Continuous
        (fun q => fderiv ℝ (fderiv ℝ F) q
          (FunctionalInequalities.KLS.BKL.Localization.noise μ hc q k) (FunctionalInequalities.KLS.BKL.Localization.noise μ hc q k)) := by
    have hnoise : Continuous (fun q => FunctionalInequalities.KLS.BKL.Localization.noise μ hc q k) :=
      (FunctionalInequalities.KLS.BKL.Localization.locallyLipschitz_noise_readable μ hc hiso k).continuous
    have h :=
      (hF.fderiv_right
        (m := (1 : WithTop ℕ∞))
        (by norm_num :
          (1 : WithTop ℕ∞) + 1 ≤ (3 : WithTop ℕ∞))).continuous_fderiv_apply
        (by norm_num :
          (1 : WithTop ℕ∞) ≠ 0)
    have h' : Continuous
        (fun q => fderiv ℝ (fderiv ℝ F) q (FunctionalInequalities.KLS.BKL.Localization.noise μ hc q k)) :=
      h.comp (continuous_id.prodMk hnoise)
    exact h'.clm_apply hnoise
  have hsum :
      Continuous
        (fun q => ∑ k, fderiv ℝ (fderiv ℝ F) q
          (FunctionalInequalities.KLS.BKL.Localization.noise μ hc q k) (FunctionalInequalities.KLS.BKL.Localization.noise μ hc q k)) := by
    exact continuous_finsetSum Finset.univ (by
      intro k hk
      exact hsecond k)
  unfold FunctionalInequalities.KLS.BKL.Localization.generator FunctionalInequalities.Probability.Diffusion.diffusionGenerator
  exact hfirst.add (continuous_const.mul hsum)
