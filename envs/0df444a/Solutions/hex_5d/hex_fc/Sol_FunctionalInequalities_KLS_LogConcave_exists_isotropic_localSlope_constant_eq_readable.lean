-- Prove2me | solution 1 for FunctionalInequalities.KLS.LogConcave.exists_isotropic_localSlope_constant_eq_readable
-- status  : ACCEPTED   (prove)
-- author  : @Lazyfill
-- created : 2026-10-26T14:43:38.075863+00:00
-- url     : https://prove2.me/submissions/32187674-f7fa-420c-bc2f-13f6b8772f46

import Definitions.hex_49.hex_c9.Def_KLSModular_FunctionalInequalities_Probability_Transport
import Definitions.hex_e2.hex_b0.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Transport
import Definitions.hex_e3.hex_8f.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Density_AbsoluteContinuity
import Definitions.hex_46.hex_98.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Density_BorellRepresentation_Intrinsic
import Definitions.hex_c4.hex_6c.Def_KLSModular_FunctionalInequalities_L2_MeanVariance
import Definitions.hex_18.hex_83.Def_KLSModular_FunctionalInequalities_L2_Transport
import Definitions.hex_a7.hex_f9.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Covariance
import Definitions.hex_ac.hex_ac.Def_KLSModular_FunctionalInequalities_Poincare_CovarianceGradient_Transport
import Definitions.hex_1f.hex_8d.Def_KLSModular_FunctionalInequalities_Poincare_CovarianceGradient_Intrinsic
import Definitions.hex_7c.hex_71.Def_KLSModular_FunctionalInequalities_Poincare_SmoothTest_Basic
import Definitions.hex_c8.hex_ed.Def_KLSModular_FunctionalInequalities_Energy_SmoothGradient_Intrinsic_Comparison
import Definitions.hex_1a.hex_d0.Def_KLSModular_FunctionalInequalities_Poincare_LocalSlope_SmoothTestComparison
import Definitions.hex_2c.hex_2b.Def_KLSModular_FunctionalInequalities_Poincare_LipschitzGradient_Comparison
import Definitions.hex_22.hex_f5.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Poincare
import Definitions.hex_47.hex_b0.Def_KLSModular_FunctionalInequalities_Probability_Covariance_Whitening
import Definitions.hex_35.hex_47.Def_KLSModular_FunctionalInequalities_KLS_LogConcave_Isotropic
import Theorems.hex_af.hex_12.Thm_FunctionalInequalities_Covariance_intrinsic_operator_inner_self_pos_readable
import Theorems.hex_4b.hex_0b.Thm_FunctionalInequalities_Covariance_operator_map_continuousLinearEquiv_readable
import Theorems.hex_ec.hex_d8.Thm_FunctionalInequalities_Energy_CovarianceGradient_relaxation_eq_ofLinearPMap_readable
import Theorems.hex_57.hex_35.Thm_FunctionalInequalities_Energy_CovarianceGradient_relaxation_mapContinuousLinearEquiv_readable
import Theorems.hex_b4.hex_c3.Thm_FunctionalInequalities_Energy_CovarianceGradient_relaxation_translateLaw_readable
import Theorems.hex_ec.hex_a5.Thm_FunctionalInequalities_Energy_SmoothGradient_Test_exists_ambient_extension_readable
import Theorems.hex_ca.hex_e5.Thm_FunctionalInequalities_KLS_BorelLogConcave_exists_integrable_exp_norm_readable
import Theorems.hex_1e.hex_12.Thm_FunctionalInequalities_KLS_LogConcave_memLp_id_two_readable
import Theorems.hex_c6.hex_37.Thm_FunctionalInequalities_KLS_LogConcave_of_continuousLinearEquiv_map_readable
import Theorems.hex_6e.hex_f8.Thm_FunctionalInequalities_Poincare_L2Energy_constant_eq_of_linearIsometryEquiv_readable
import Theorems.hex_ad.hex_3e.Thm_FunctionalInequalities_Poincare_SmoothTest_constant_eq_lipschitz_readable
import Theorems.hex_80.hex_f4.Thm_FunctionalInequalities_Poincare_SmoothTest_holds_iff_localSlope_readable
import Theorems.hex_69.hex_03.Thm_FunctionalInequalities_Probability_affineSupport_intrinsicMeasure_readable
import Theorems.hex_fd.hex_e3.Thm_FunctionalInequalities_Probability_affineSupport_mapContinuousLinearEquiv_readable
import Theorems.hex_61.hex_8c.Thm_FunctionalInequalities_Probability_affineSupport_translateLaw_readable
import Theorems.hex_24.hex_12.Thm_FunctionalInequalities_exists_whitening_of_isSymmetric_readable

section
noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
section
universe u v
section Translation
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (ν : MeasureTheory.ProbabilityMeasure V) (c : V)
variable [CompleteSpace V]
/-- Translation does not change the covariance operator. -/
theorem FunctionalInequalities.Covariance.operator_translateLaw :
    Covariance.operator (Probability.translateLaw ν c : Measure V) = Covariance.operator (ν : Measure V) := by
  unfold Covariance.operator
  rw [Probability.coe_translateLaw, ProbabilityTheory.covarianceBilin_map_const_add]
end Translation
section ContinuousLinearEquiv
variable {V₁ : Type u} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [MeasurableSpace V₁] [BorelSpace V₁]
variable {V₂ : Type v} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂]
variable (ν : MeasureTheory.ProbabilityMeasure V₁) (T : V₁ ≃L[ℝ] V₂)
variable [CompleteSpace V₁] [SecondCountableTopology V₁] [CompleteSpace V₂] [SecondCountableTopology V₂]
omit [SecondCountableTopology V₁] in
/-- The covariance operator of the image law. -/
theorem FunctionalInequalities.Covariance.operator_mapContinuousLinearEquiv :
    Covariance.operator (Probability.mapContinuousLinearEquiv ν T : Measure V₂) =
      ((T : V₁ →L[ℝ] V₂).comp (Covariance.operator (ν : Measure V₁))).comp
        (T : V₁ →L[ℝ] V₂).adjoint :=
  Covariance.operator_map_continuousLinearEquiv_readable (ν : Measure V₁) T
omit [SecondCountableTopology V₁] in
/-- The barycenter of the image law is the image of the barycenter. -/
theorem FunctionalInequalities.Probability.integral_id_mapContinuousLinearEquiv (hint : Integrable id (ν : Measure V₁)) :
    ∫ y, y ∂(Probability.mapContinuousLinearEquiv ν T : Measure V₂) = T (∫ x, x ∂(ν : Measure V₁)) := by
  rw [Probability.coe_mapContinuousLinearEquiv, integral_map T.continuous.measurable.aemeasurable
    continuous_id'.aestronglyMeasurable]
  have hint' : Integrable (fun x : V₁ ↦ x) (ν : Measure V₁) := hint
  exact (T : V₁ →L[ℝ] V₂).integral_comp_comm hint'
omit [CompleteSpace V₁] [SecondCountableTopology V₁] [CompleteSpace V₂] in
/-- The image law keeps a finite second moment. -/
theorem FunctionalInequalities.Probability.memLp_id_two_mapContinuousLinearEquiv (h : MemLp id 2 (ν : Measure V₁)) :
    MemLp id 2 (Probability.mapContinuousLinearEquiv ν T : Measure V₂) := by
  rw [Probability.coe_mapContinuousLinearEquiv, memLp_map_measure_iff aestronglyMeasurable_id
    T.continuous.measurable.aemeasurable]
  exact (T : V₁ →L[ℝ] V₂).comp_memLp' h
variable [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
omit [CompleteSpace V₁] [CompleteSpace V₂] [FiniteDimensional ℝ V₁] in
/-- A full affine support stays full under a continuous linear equivalence. -/
theorem FunctionalInequalities.Probability.affineSupport_mapContinuousLinearEquiv_eq_top (h : affineSupport ν = ⊤) :
    affineSupport (mapContinuousLinearEquiv ν T) = ⊤ := by
  rw [affineSupport_mapContinuousLinearEquiv_readable, h]
  exact AffineMap.map_top_of_surjective _ T.surjective
end ContinuousLinearEquiv
end
end
end

section
noncomputable section
open MeasureTheory Set Topology
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
/-- Log-concavity is retained on the direction of the affine support, even for singular
ambient laws and a zero-dimensional carrier. -/
theorem FunctionalInequalities.KLS.LogConcave.intrinsicMeasure {μ : ProbabilityMeasure E} (hμ : LogConcave μ) :
    LogConcave (Probability.intrinsicMeasure μ) :=
  hμ.of_affineIsometry_map (Probability.intrinsicMeasure μ) (Probability.reconstruct μ)
    (Probability.measurePreserving_reconstruct μ).map_eq
omit [CompleteSpace E] in
/-- The intrinsic support has nonempty interior. This includes the singleton topology in
dimension zero and does not assert that the boundary has zero probability mass. -/
theorem FunctionalInequalities.KLS.LogConcave.interior_intrinsic_support_nonempty {μ : ProbabilityMeasure E}
    (hμ : LogConcave μ) :
    (interior (Probability.intrinsicMeasure μ :
      Measure (Probability.affineSupport μ).direction).support).Nonempty := by
  apply hμ.intrinsicMeasure.convex_support.interior_nonempty_iff_affineSpan_eq_top.mpr
  exact Probability.affineSupport_intrinsicMeasure_readable μ
end
end
end

section
noncomputable section
open MeasureTheory Filter Metric Set Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
section Intrinsic
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [FiniteDimensional ℝ F]
omit [CompleteSpace F] in
/-- Every compact-set log-concave probability law is absolutely continuous in its own affine
support coordinates. Singular ambient measures and the zero-dimensional support are included. -/
theorem FunctionalInequalities.KLS.LogConcave.intrinsic_absolutelyContinuous {μ : ProbabilityMeasure F}
    (hμ : LogConcave μ) (m : Measure (Probability.affineSupport μ).direction)
    [m.IsAddHaarMeasure] :
    (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) ≪ m :=
  hμ.intrinsicMeasure.absolutelyContinuous_of_interior_support_nonempty m
    hμ.interior_intrinsic_support_nonempty
end Intrinsic
end
end
end

section
noncomputable section
open MeasureTheory Set Topology Filter
section Intrinsic
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [FiniteDimensional ℝ F]
section
omit [CompleteSpace F] in
/-- The intrinsic law of a log-concave probability has an exponential moment: some positive
rate `t` makes `exp (t ‖v‖)` integrable. This is the tail estimate behind the moment
conclusion and is stated separately because it is the form proved in the literature. -/
theorem FunctionalInequalities.KLS.LogConcave.intrinsic_integrable_exp_norm {μ : ProbabilityMeasure F}
    (hμ : LogConcave μ) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun v ↦ Real.exp (t * ‖v‖))
      (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) :=
  ((borel_iff _).1 hμ.intrinsicMeasure).exists_integrable_exp_norm_readable
omit [CompleteSpace F] in
/-- The intrinsic law of a log-concave probability has finite moments of every order.
It follows from the exponential moment and Mathlib's `IntegrableExpMul`. -/
theorem FunctionalInequalities.KLS.LogConcave.intrinsic_integrable_norm_pow {μ : ProbabilityMeasure F}
    (hμ : LogConcave μ) (p : ℕ) :
    Integrable (fun v ↦ ‖v‖ ^ p)
      (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) := by
  obtain ⟨t, ht, hint⟩ := hμ.intrinsic_integrable_exp_norm
  exact Probability.integrable_norm_pow_of_integrable_exp_norm ht hint p
end
end Intrinsic
end
end

section
noncomputable section
open MeasureTheory
section
variable {α : Type*} [MeasurableSpace α]
/-- The Hilbert-space mean agrees with the integral of any representative supplied by `Lp`. -/
theorem FunctionalInequalities.L2.mean_eq_integral (μ : ProbabilityMeasure α) (f : Lp ℝ 2 (μ : Measure α)) :
    mean μ f = ∫ x, f x ∂(μ : Measure α) := by
  rw [mean, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [const_coeFn μ 1] with x hx
  simp [hx]
/-- The centered representative is pointwise `f - mean μ f` almost everywhere. -/
theorem FunctionalInequalities.L2.center_coeFn (μ : ProbabilityMeasure α) (f : Lp ℝ 2 (μ : Measure α)) :
    center μ f =ᵐ[(μ : Measure α)] fun x ↦ f x - mean μ f := by
  exact (Lp.coeFn_sub f (const μ (mean μ f))).trans
    (ae_eq_rfl.sub (const_coeFn μ (mean μ f)))
/-- Coercing the `NNReal` variance to `ℝ` gives the squared norm of the centered part. -/
@[simp, norm_cast]
theorem FunctionalInequalities.L2.coe_variance (μ : ProbabilityMeasure α) (f : Lp ℝ 2 (μ : Measure α)) :
    (variance μ f : ℝ) = ‖center μ f‖ ^ 2 := by
  rfl
/-- The intrinsic `L²` variance agrees, after coercion, with Mathlib's variance of the
representative supplied by the `Lp` element. -/
theorem FunctionalInequalities.L2.coe_variance_eq_pointwise (μ : ProbabilityMeasure α)
    (f : Lp ℝ 2 (μ : Measure α)) :
    (variance μ f : ℝ) = ProbabilityTheory.variance f (μ : Measure α) := by
  rw [coe_variance, ← real_inner_self_eq_norm_sq (center μ f),
    MeasureTheory.L2.inner_def,
    ProbabilityTheory.variance_eq_integral (Lp.aestronglyMeasurable f).aemeasurable]
  apply integral_congr_ae
  filter_upwards [center_coeFn μ f] with x hx
  rw [hx, mean_eq_integral]
  simp [Real.norm_eq_abs]
end
end
end

section
noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
section
universe u v
section
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (ν : MeasureTheory.ProbabilityMeasure V) (c : V)
omit [InnerProductSpace ℝ V] in
theorem FunctionalInequalities.L2.Translation.pullback_coeFn (f : Lp ℝ 2 (Probability.translateLaw ν c : Measure V)) :
    pullback ν c f =ᵐ[(ν : Measure V)] fun x ↦ f (c + x) :=
  Lp.coeFn_compMeasurePreserving f (Probability.measurePreserving_translate ν c)
omit [InnerProductSpace ℝ V] in
/-- Pullback along the translation preserves the intrinsic `L²` variance. -/
theorem FunctionalInequalities.L2.Translation.variance_pullbackEquiv
    (f : Lp ℝ 2 (Probability.translateLaw ν c : Measure V)) :
    L2.variance ν (pullbackEquiv ν c f) = L2.variance (Probability.translateLaw ν c) f := by
  apply NNReal.eq
  rw [L2.coe_variance_eq_pointwise, L2.coe_variance_eq_pointwise, pullbackEquiv_apply,
    ProbabilityTheory.variance_congr (pullback_coeFn ν c f)]
  exact (Probability.measurePreserving_translate ν c).variance_fun_comp
    (Lp.aestronglyMeasurable f).aemeasurable
end
section
variable {V₁ : Type u} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [MeasurableSpace V₁] [BorelSpace V₁]
variable {V₂ : Type v} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂]
variable (ν : MeasureTheory.ProbabilityMeasure V₁) (T : V₁ ≃L[ℝ] V₂)
theorem FunctionalInequalities.L2.ContinuousLinearEquiv.pullback_coeFn (f : Lp ℝ 2 (Probability.mapContinuousLinearEquiv ν T : Measure V₂)) :
    pullback ν T f =ᵐ[(ν : Measure V₁)] fun x ↦ f (T x) :=
  Lp.coeFn_compMeasurePreserving f (Probability.measurePreserving_mapContinuousLinearEquiv ν T)
/-- Pullback along `T` preserves the intrinsic `L²` variance. -/
theorem FunctionalInequalities.L2.ContinuousLinearEquiv.variance_pullbackEquiv
    (f : Lp ℝ 2 (Probability.mapContinuousLinearEquiv ν T : Measure V₂)) :
    L2.variance ν (pullbackEquiv ν T f) = L2.variance (Probability.mapContinuousLinearEquiv ν T) f := by
  apply NNReal.eq
  rw [L2.coe_variance_eq_pointwise, L2.coe_variance_eq_pointwise, pullbackEquiv_apply,
    ProbabilityTheory.variance_congr (pullback_coeFn ν T f)]
  exact (Probability.measurePreserving_mapContinuousLinearEquiv ν T).variance_fun_comp
    (Lp.aestronglyMeasurable f).aemeasurable
end
end
end
end

section
noncomputable section
open MeasureTheory Filter Topology
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
  {μ : MeasureTheory.ProbabilityMeasure E} (hμ : FunctionalInequalities.KLS.LogConcave μ)
include hμ in
/-- The intrinsic law of a log-concave probability has a finite second moment, so its
covariance operator is the genuine centered covariance. -/
theorem FunctionalInequalities.KLS.LogConcave.intrinsic_memLp_id_two :
    MemLp id 2
      (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  simpa using hμ.intrinsic_integrable_norm_pow 2
end
end
end

section
noncomputable section
open MeasureTheory
section
open FunctionalInequalities.Energy.CovarianceGradient
universe u v
section Translation
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]
  (ν : MeasureTheory.ProbabilityMeasure V) (c : V)
/-- The optimal `L²` Poincaré constant of the covariance relaxation is translation invariant. -/
theorem FunctionalInequalities.Poincare.CovarianceGradient.constant_translateLaw :
    Poincare.L2Energy.constant (Probability.translateLaw ν c) (relaxation (Probability.translateLaw ν c)) =
      Poincare.L2Energy.constant ν (relaxation ν) :=
  Poincare.L2Energy.constant_eq_of_linearIsometryEquiv_readable ν (Probability.translateLaw ν c)
    (relaxation ν) (relaxation (Probability.translateLaw ν c)) (L2.Translation.pullbackEquiv ν c)
    (L2.Translation.variance_pullbackEquiv ν c) (relaxation_translateLaw_readable ν c)
end Translation
section LinearEquiv
variable {V₁ : Type u} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [MeasurableSpace V₁] [BorelSpace V₁] [SecondCountableTopology V₁]
  {V₂ : Type v} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [SecondCountableTopology V₂]
  (ν : MeasureTheory.ProbabilityMeasure V₁) (T : V₁ ≃L[ℝ] V₂)
omit [SecondCountableTopology V₁] in
/-- The optimal `L²` Poincaré constant of the covariance relaxation is invariant under continuous
linear equivalences. -/
theorem FunctionalInequalities.Poincare.CovarianceGradient.constant_mapContinuousLinearEquiv :
    Poincare.L2Energy.constant (Probability.mapContinuousLinearEquiv ν T) (relaxation (Probability.mapContinuousLinearEquiv ν T)) =
      Poincare.L2Energy.constant ν (relaxation ν) :=
  Poincare.L2Energy.constant_eq_of_linearIsometryEquiv_readable ν (Probability.mapContinuousLinearEquiv ν T)
    (relaxation ν) (relaxation (Probability.mapContinuousLinearEquiv ν T)) (L2.ContinuousLinearEquiv.pullbackEquiv ν T)
    (L2.ContinuousLinearEquiv.variance_pullbackEquiv ν T) (relaxation_mapContinuousLinearEquiv_readable ν T)
end LinearEquiv
end
end
end

section
noncomputable section
open MeasureTheory
section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
/-- Unfolding the affine constant exposes the generic `L²` optimizer of the intrinsic law at the
sequential relaxation of the covariance pre-energy. -/
theorem FunctionalInequalities.Poincare.CovarianceGradient.Intrinsic.constant_eq (μ : ProbabilityMeasure E) :
    constant μ = L2Energy.constant (Probability.intrinsicMeasure μ)
      ((Energy.CovarianceGradient.preEnergy (Probability.intrinsicMeasure μ)).sequentialRelaxation) :=
  rfl
end
end
end

section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ContDiff
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
  [MeasurableSpace E]
/-- Source: local order consequence of `constant` and Mathlib's `iInf_le_of_le`.
Every finite valid constant bounds the optimal constant from above. -/
theorem FunctionalInequalities.Poincare.SmoothTest.constant_le {μ : Measure E} {C : NNReal}
    (hC : Holds μ (C : ℝ)) :
    constant μ ≤ (C : ENNReal) := by
  exact iInf_le_of_le ⟨C, hC⟩ le_rfl
/-- Source: local order consequence of `constant` and Mathlib's `le_iInf`.
A lower bound for every finite valid constant bounds the optimal constant from below. -/
theorem FunctionalInequalities.Poincare.SmoothTest.le_constant {μ : Measure E} {L : ENNReal}
    (hL : ∀ C : NNReal, Holds μ (C : ℝ) → L ≤ (C : ENNReal)) :
    L ≤ constant μ := by
  refine le_iInf fun C ↦ ?_
  exact hL C.1 C.2
end
end
end

section
noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff
section
open FunctionalInequalities.Energy.Euclidean
universe u
private theorem FunctionalInequalities.Energy.SmoothGradient.pullbackTest_energy_le
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [MeasurableSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} (f : Test ν)
    (φ : X → Y) (hφ : ContDiff ℝ ∞ φ) (hlip : LipschitzWith 1 φ)
    (hmp : MeasurePreserving φ (μ : Measure X) (ν : Measure Y)) :
    (FunctionalInequalities.Energy.SmoothGradient.pullbackTest f φ hφ hlip hmp).energy ≤ f.energy := by
  apply NNReal.coe_le_coe.mp
  calc
    _ ≤ ∫ x, ‖gradient f (φ x)‖ ^ 2 ∂(μ : Measure X) := by
      apply integral_mono (FunctionalInequalities.Energy.SmoothGradient.pullbackTest f φ hφ hlip hmp).gradient_sq_integrable
        (hmp.integrable_comp_of_integrable f.gradient_sq_integrable)
      intro x
      exact pow_le_pow_left₀ (norm_nonneg _) (FunctionalInequalities.Energy.SmoothGradient.norm_gradient_comp_le f.contDiff hφ hlip x) 2
    _ = _ := by
      have h := integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ f.gradient_sq_integrable.aestronglyMeasurable)
      simpa only [hmp.map_eq, Test.coe_energy] using h.symm
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
  (μ : MeasureTheory.ProbabilityMeasure E)
section
/-- Restriction has the expected `L²` realization and does not increase raw energy.
Source: the tangential-gradient projection argument in the local Blueprint comparison. -/
theorem FunctionalInequalities.Energy.SmoothGradient.Test.exists_intrinsic_restriction (f : Energy.SmoothGradient.Test μ) :
    ∃ g : Energy.SmoothGradient.Test (Probability.intrinsicMeasure μ),
      (∀ v, g v = f (Probability.reconstruct μ v)) ∧
      g.toL2 = toIntrinsicL2 μ f.toL2 ∧ g.energy ≤ f.energy := by
  let φ := Probability.reconstruct μ
  have hφ : ContDiff ℝ ∞ φ := φ.toContinuousAffineMap.contDiff
  let g := FunctionalInequalities.Energy.SmoothGradient.pullbackTest f φ hφ φ.isometry.lipschitz
    (Probability.measurePreserving_reconstruct μ)
  exact ⟨g, fun _ ↦ rfl, rfl,
    pullbackTest_energy_le f φ hφ φ.isometry.lipschitz
      (Probability.measurePreserving_reconstruct μ)⟩
end
end
end
end

section
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
/-- Step 6: equality of the infima of valid finite constants on this same coordinate space.
The subtype infimum is the existing Poincare.LocalSlope.Holds definition, without a second intrinsic map. -/
theorem FunctionalInequalities.Poincare.SmoothTest.constant_eq_localSlope_infimum (ν : ProbabilityMeasure E) (m : Measure E)
    [Measure.IsAddHaarMeasure m] (hν : (ν : Measure E) ≪ m) :
    constant (ν : Measure E) =
      ⨅ C : {C : NNReal // Poincare.LocalSlope.Holds ν C}, (C.1 : ENNReal) := by
  apply le_antisymm
  · refine le_iInf fun C => ?_
    exact constant_le ((holds_iff_localSlope_readable ν m hν C.1).mpr C.2)
  · apply le_constant
    intro C hC
    exact iInf_le_of_le ⟨C, (holds_iff_localSlope_readable ν m hν C).mp hC⟩ le_rfl
/-- Smooth inequalities transport between the ambient law and its intrinsic law without
absolute continuity. Restriction decreases energy, while normal-constant extension preserves it. -/
private theorem FunctionalInequalities.Poincare.SmoothTest.holds_iff_intrinsicMeasure (μ : ProbabilityMeasure E) (C : NNReal) :
    Holds (μ : Measure E) (C : ℝ) ↔
      Holds (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) (C : ℝ) := by
  let ν := Probability.intrinsicMeasure μ
  have hvar (f : Energy.SmoothGradient.Test μ)
      (g : Energy.SmoothGradient.Test ν)
      (heq : ∀ v, g v = f (Probability.reconstruct μ v)) :
      ProbabilityTheory.variance g.toFun (ν : Measure (Probability.affineSupport μ).direction) =
        ProbabilityTheory.variance f.toFun (μ : Measure E) := by
    calc
      _ = ProbabilityTheory.variance (fun v => f (Probability.reconstruct μ v))
          (ν : Measure (Probability.affineSupport μ).direction) :=
        congrArg (fun k => ProbabilityTheory.variance k (ν : Measure _)) (funext heq)
      _ = _ := (Probability.measurePreserving_reconstruct μ).variance_fun_comp
        f.contDiff.continuous.aemeasurable
  constructor
  · intro h
    refine ⟨inferInstance, C.2, ?_⟩
    intro g hg
    let gt : Energy.SmoothGradient.Test ν :=
      ⟨g, hg.smooth', hg.memLp_two, hg.energy_integrable⟩
    obtain ⟨f, heq, _, henergy⟩ :=
      Energy.SmoothGradient.Test.exists_ambient_extension_readable μ gt
    have he : energy (μ : Measure E) f.toFun = energy (ν : Measure _) gt.toFun :=
      congrArg (fun c : NNReal => (c : ℝ)) henergy
    change ProbabilityTheory.variance gt.toFun (ν : Measure _) ≤ C * energy (ν : Measure _) gt.toFun
    rw [hvar f gt (fun v => (heq v).symm), ← he]
    exact h.variance_le ⟨f.contDiff, f.memLp_two, f.gradient_sq_integrable⟩
  · intro h
    refine ⟨inferInstance, C.2, ?_⟩
    intro f hf
    let ft : Energy.SmoothGradient.Test μ :=
      ⟨f, hf.smooth', hf.memLp_two, hf.energy_integrable⟩
    obtain ⟨g, heq, _, henergy⟩ :=
      Energy.SmoothGradient.Test.exists_intrinsic_restriction μ ft
    have he : energy (ν : Measure _) g.toFun ≤ energy (μ : Measure E) ft.toFun :=
      NNReal.coe_le_coe.mpr henergy
    have hb := h.variance_le ⟨g.contDiff, g.memLp_two, g.gradient_sq_integrable⟩
    change ProbabilityTheory.variance ft.toFun (μ : Measure E) ≤ C * energy (μ : Measure E) ft.toFun
    rw [← hvar ft g heq]
    exact hb.trans (mul_le_mul_of_nonneg_left he C.2)
/-- Step 7: the exact ambient / intrinsic / literature chain from the Blueprint theorem.
Use the proved smooth-test restriction and normal-constant extension for the first equality.
The Haar reference lives on the direction of the affine support; zero dimension is included. -/
theorem FunctionalInequalities.Poincare.SmoothTest.constant_eq_intrinsicMeasure_and_localSlope (μ : ProbabilityMeasure E)
    (m : Measure (Probability.affineSupport μ).direction) [Measure.IsAddHaarMeasure m]
    (hμ : (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) ≪ m) :
    constant (μ : Measure E) =
        constant (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) ∧
      constant (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) =
        Poincare.LocalSlope.Intrinsic.constant μ := by
  constructor
  · apply le_antisymm
    · apply le_constant
      intro C hC
      exact constant_le ((holds_iff_intrinsicMeasure μ C).mpr hC)
    · apply le_constant
      intro C hC
      exact constant_le ((holds_iff_intrinsicMeasure μ C).mp hC)
  · exact constant_eq_localSlope_infimum (Probability.intrinsicMeasure μ) m hμ
end
end
end

section
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
section
open FunctionalInequalities.Energy.Euclidean
universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V]
variable (ν : MeasureTheory.ProbabilityMeasure V) (m : MeasureTheory.Measure V) [m.IsAddHaarMeasure]
section Bridge
section
/-- With identity covariance, the covariance relaxation of `def:affine-poincare-constant` is the
Lipschitz gradient relaxation. -/
theorem FunctionalInequalities.Energy.CovarianceGradient.relaxation_eq_lipschitz (hac : (ν : Measure V) ≪ m)
    (hfr : (ν : Measure V) (frontier (ν : Measure V).support) = 0)
    (hcov : Covariance.operator (ν : Measure V) = ContinuousLinearMap.id ℝ V) :
    relaxation ν = Energy.LipschitzGradient.relaxation ν m hac :=
  relaxation_eq_ofLinearPMap_readable ν (ContinuousLinearMap.id ℝ V) hac hfr
    (fun v ↦ by rw [hcov, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq])
end
end Bridge
end
end
end

section
noncomputable section
open MeasureTheory
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
/-- The ambient smooth-test, intrinsic smooth-test, and intrinsic literature optima agree
for every log-concave probability law. Absolute continuity is derived, not assumed. -/
theorem FunctionalInequalities.KLS.LogConcave.smoothTest_constant_eq_intrinsic_and_localSlope
    {μ : ProbabilityMeasure E} (hμ : KLS.LogConcave μ) :
    Poincare.SmoothTest.constant (μ : Measure E) =
        Poincare.SmoothTest.constant (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) ∧
      Poincare.SmoothTest.constant (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) =
        Poincare.LocalSlope.Intrinsic.constant μ :=
  Poincare.SmoothTest.constant_eq_intrinsicMeasure_and_localSlope μ Measure.addHaar
    (hμ.intrinsic_absolutelyContinuous Measure.addHaar)
/-- The smooth-test optimum equals the literature optimum for every log-concave law. -/
theorem FunctionalInequalities.KLS.LogConcave.smoothTest_constant_eq_localSlope
    {μ : ProbabilityMeasure E} (hμ : KLS.LogConcave μ) :
    Poincare.SmoothTest.constant (μ : Measure E) = Poincare.LocalSlope.Intrinsic.constant μ :=
  (smoothTest_constant_eq_intrinsic_and_localSlope hμ).1.trans
    (smoothTest_constant_eq_intrinsic_and_localSlope hμ).2
end
end
end

section
noncomputable section
open InnerProductSpace
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
section
variable [MeasurableSpace V] [BorelSpace V] [CompleteSpace V]
/-- A positive definite covariance operator has a self-adjoint whitening `W` with
`⟪Σ (W u), W v⟫ = ⟪u, v⟫`, so that `W ∘ Σ ∘ W = 1`. -/
theorem FunctionalInequalities.Covariance.exists_whitening (μ : MeasureTheory.Measure V)
    (hpos : ∀ v, v ≠ 0 → 0 < inner ℝ (operator μ v) v) :
    ∃ W : V ≃L[ℝ] V, (W : V →L[ℝ] V).adjoint = W ∧
      ∀ u v, inner ℝ (operator μ (W u)) (W v) = inner ℝ u v := by
  refine exists_whitening_of_isSymmetric_readable (operator μ) ?_ hpos
  intro x y
  calc inner ℝ (operator μ x) y = ProbabilityTheory.covarianceBilin μ x y := operator_inner μ x y
    _ = ProbabilityTheory.covarianceBilin μ y x := ProbabilityTheory.covarianceBilin_comm x y
    _ = inner ℝ (operator μ y) x := (operator_inner μ y x).symm
    _ = inner ℝ x (operator μ y) := real_inner_comm _ _
end
end
end
end

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open FunctionalInequalities.Energy FunctionalInequalities.Energy.Euclidean FunctionalInequalities.Probability
section Euclidean
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [MeasurableSpace V₁] [BorelSpace V₁] [SecondCountableTopology V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [SecondCountableTopology V₂] [FiniteDimensional ℝ V₂]
section
omit [CompleteSpace V₁] [SecondCountableTopology V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₂] [SecondCountableTopology V₂] [FiniteDimensional ℝ V₂] in
/-- The image of a log-concave law under a continuous linear equivalence is log-concave. -/
theorem FunctionalInequalities.KLS.LogConcave.mapContinuousLinearEquiv {ν : ProbabilityMeasure V₁} (hν : LogConcave ν) (T : V₁ ≃L[ℝ] V₂) :
    LogConcave (Probability.mapContinuousLinearEquiv ν T) :=
  hν.of_continuousLinearEquiv_map_readable _ T.symm (Probability.measurePreserving_mapContinuousLinearEquiv_symm ν T).map_eq
end
section
omit [CompleteSpace V₁] [SecondCountableTopology V₁] [FiniteDimensional ℝ V₁] in
omit [InnerProductSpace ℝ V₁] in
/-- Translation keeps a finite second moment. -/
theorem FunctionalInequalities.Probability.memLp_id_two_translateLaw
    (ν : ProbabilityMeasure V₁) (c : V₁) (h : MemLp id 2 (ν : Measure V₁)) :
    MemLp id 2 (translateLaw ν c : Measure V₁) := by
  rw [coe_translateLaw]
  exact (measurableEmbedding_addLeft c).memLp_map_measure_iff.mpr ((memLp_const c).add h)
end
section
omit [CompleteSpace V₁] [BorelSpace V₁] [SecondCountableTopology V₁] in
/-- A log-concave law with full affine support has support with nonempty interior. -/
theorem FunctionalInequalities.KLS.LogConcave.interior_support_nonempty_of_affineSupport_eq_top {ν : ProbabilityMeasure V₁}
    (hν : LogConcave ν) (h : affineSupport ν = ⊤) :
    (interior (ν : Measure V₁).support).Nonempty :=
  hν.convex_support.interior_nonempty_iff_affineSpan_eq_top.mpr h
end
end Euclidean
section Statements
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
/-- The centered and whitened intrinsic law of a log-concave law: there is an isotropic log-concave
law on the direction space with the same affine covariance Poincaré constant, equal to its literature
constant. -/
theorem solution {μ : ProbabilityMeasure E}
    (hμ : FunctionalInequalities.KLS.LogConcave μ) :
    ∃ ν' : ProbabilityMeasure (FunctionalInequalities.Probability.affineSupport μ).direction,
      FunctionalInequalities.KLS.LogConcave ν' ∧ FunctionalInequalities.KLS.Isotropic ν' ∧ FunctionalInequalities.Poincare.CovarianceGradient.Intrinsic.constant μ = FunctionalInequalities.Poincare.LocalSlope.Intrinsic.constant ν' := by
  set ν := FunctionalInequalities.Probability.intrinsicMeasure μ with hνdef
  have hν : FunctionalInequalities.KLS.LogConcave ν := hμ.intrinsicMeasure
  have hν2 : MemLp id 2 (ν : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) := hμ.intrinsic_memLp_id_two
  have hpos : ∀ v : (FunctionalInequalities.Probability.affineSupport μ).direction, v ≠ 0 →
      0 < inner ℝ (FunctionalInequalities.Covariance.operator (ν : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) v) v :=
    fun v hv ↦ FunctionalInequalities.Covariance.intrinsic_operator_inner_self_pos_readable μ hμ.memLp_id_two_readable hv
  obtain ⟨W, hWadj, hW⟩ := FunctionalInequalities.Covariance.exists_whitening (ν : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) hpos
  set c : (FunctionalInequalities.Probability.affineSupport μ).direction := -∫ x, x ∂(ν : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) with hcdef
  set νc := FunctionalInequalities.Probability.translateLaw ν c with hνc
  set νt := FunctionalInequalities.Probability.mapContinuousLinearEquiv νc W with hνt
  have hνc_lc : FunctionalInequalities.KLS.LogConcave νc := hν.translateLaw c
  have hνt_lc : FunctionalInequalities.KLS.LogConcave νt := hνc_lc.mapContinuousLinearEquiv W
  have hνc2 : MemLp id 2 (νc : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) := FunctionalInequalities.Probability.memLp_id_two_translateLaw ν c hν2
  have hνt2 : MemLp id 2 (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) := FunctionalInequalities.Probability.memLp_id_two_mapContinuousLinearEquiv νc W hνc2
  have hmean_c : ∫ x, x ∂(νc : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) = 0 :=
    FunctionalInequalities.Probability.integral_id_translateLaw_neg_integral ν (hν2.integrable one_le_two)
  have hmean_t : ∫ y, y ∂(νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) = 0 := by
    rw [hνt, FunctionalInequalities.Probability.integral_id_mapContinuousLinearEquiv νc W (hνc2.integrable one_le_two), hmean_c, map_zero]
  have hcov_c : FunctionalInequalities.Covariance.operator (νc : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) = FunctionalInequalities.Covariance.operator (ν : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) :=
    FunctionalInequalities.Covariance.operator_translateLaw ν c
  have hcov_t : FunctionalInequalities.Covariance.operator (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) = ContinuousLinearMap.id ℝ _ := by
    rw [hνt, FunctionalInequalities.Covariance.operator_mapContinuousLinearEquiv, hcov_c, hWadj]
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [← hWadj, ContinuousLinearMap.adjoint_inner_left, hWadj]
    exact hW u v
  have hiso : FunctionalInequalities.KLS.Isotropic νt := ⟨hνt2, hmean_t, hcov_t⟩
  -- full support of the whitened law
  have htop : FunctionalInequalities.Probability.affineSupport νt = ⊤ := by
    apply FunctionalInequalities.Probability.affineSupport_mapContinuousLinearEquiv_eq_top
    rw [hνc, FunctionalInequalities.Probability.affineSupport_translateLaw_readable, FunctionalInequalities.Probability.affineSupport_intrinsicMeasure_readable]
    exact AffineMap.map_top_of_surjective _ (AffineEquiv.constVAdd ℝ _ c).surjective
  have hi : (interior (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction).support).Nonempty :=
    hνt_lc.interior_support_nonempty_of_affineSupport_eq_top htop
  have hac : (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) ≪ (Measure.addHaar : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) :=
    hνt_lc.absolutelyContinuous_haar Measure.addHaar hi
  have hfr : (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) (frontier (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction).support) = 0 :=
    hνt_lc.frontier_support_eq_zero hi
  refine ⟨νt, hνt_lc, hiso, ?_⟩
  calc FunctionalInequalities.Poincare.CovarianceGradient.Intrinsic.constant μ
      = FunctionalInequalities.Poincare.L2Energy.constant ν (FunctionalInequalities.Energy.CovarianceGradient.relaxation ν) := FunctionalInequalities.Poincare.CovarianceGradient.Intrinsic.constant_eq μ
    _ = FunctionalInequalities.Poincare.L2Energy.constant νc (FunctionalInequalities.Energy.CovarianceGradient.relaxation νc) :=
        (FunctionalInequalities.Poincare.CovarianceGradient.constant_translateLaw ν c).symm
    _ = FunctionalInequalities.Poincare.L2Energy.constant νt (FunctionalInequalities.Energy.CovarianceGradient.relaxation νt) :=
        (FunctionalInequalities.Poincare.CovarianceGradient.constant_mapContinuousLinearEquiv νc W).symm
    _ = FunctionalInequalities.Poincare.L2Energy.constant νt (FunctionalInequalities.Energy.LipschitzGradient.relaxation νt Measure.addHaar hac) := by
        rw [FunctionalInequalities.Energy.CovarianceGradient.relaxation_eq_lipschitz νt Measure.addHaar hac hfr hcov_t]
    _ = FunctionalInequalities.Poincare.SmoothTest.constant (νt : Measure (FunctionalInequalities.Probability.affineSupport μ).direction) :=
        (FunctionalInequalities.Poincare.SmoothTest.constant_eq_lipschitz_readable νt Measure.addHaar hac hfr).symm
    _ = FunctionalInequalities.Poincare.LocalSlope.Intrinsic.constant νt := hνt_lc.smoothTest_constant_eq_localSlope
