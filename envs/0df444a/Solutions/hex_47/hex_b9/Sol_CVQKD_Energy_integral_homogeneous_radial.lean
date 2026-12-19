-- Prove2me | solution 1 for CVQKD.Energy.integral_homogeneous_radial
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:19.173853+00:00
-- url     : https://prove2.me/submissions/0f095fe6-e3b6-4208-ac06-da825387b7e8

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

noncomputable section

section
/-! A focused homogeneous-integrand interface to Mathlib's existing Haar
polar-coordinate theorem. The unit-sphere measure is left unnormalized;
the optical full-space moments will determine its angular factors exactly. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set Metric
namespace CVQKD.Energy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Polar integration for an actual integrable scalar field, with the
checked real-volume power `dim-1`. -/
private theorem integral_polar_field (f : V → ℂ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ u : sphere (0 : V) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ V - 1) • f (r • u.val))
        ∂μ.toSphere := by
  let F : sphere (0 : V) 1 × Ioi (0 : ℝ) → ℂ :=
    fun p => f ((homeomorphUnitSphereProd V).symm p).val
  have hF : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) := by
    apply (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _) (g := F)).mp
    have hsub : Integrable (fun x : ({(0 : V)}ᶜ : Set V) => f x.val) (μ.comap (↑)) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
    simpa only [F, Function.comp_def, Homeomorph.symm_apply_apply] using hsub
  calc
    _ = ∫ x : ({(0 : V)}ᶜ : Set V), f x.val ∂μ.comap (↑) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ V - 1)) := by
      simpa only [F, Homeomorph.symm_apply_apply] using
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) F
    _ = ∫ u, (∫ r, F (u,r) ∂Measure.volumeIoiPow (Module.finrank ℝ V - 1)) ∂μ.toSphere :=
      integral_prod F hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      simp only [F, homeomorphUnitSphereProd_symm_apply_coe, Measure.volumeIoiPow,
        ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · rw [integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r ^ (Module.finrank ℝ V - 1)) • f (r • u.val))]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _)]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal
end CVQKD.Energy
end

/-! A focused homogeneous-integrand interface to Mathlib's existing Haar
polar-coordinate theorem. The unit-sphere measure is left unnormalized;
the optical full-space moments will determine its angular factors exactly. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

theorem solution (g : V → ℂ) (w : ℝ → ℂ) (k : ℕ)
    (hg : ∀ (r : ℝ), 0 < r → ∀ x : V, g (r • x) = (r ^ k : ℝ) • g x)
    (hf : Integrable (fun x => w ‖x‖ * g x) μ) :
    (∫ x, w ‖x‖ * g x ∂μ) =
      (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ V - 1 + k) : ℝ) • w r) *
        (∫ u : sphere (0 : V) 1, g u.val ∂μ.toSphere) := by
  rw [integral_polar_field μ _ hf]
  calc
    _ = ∫ u : sphere (0 : V) 1,
        (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ V - 1 + k) : ℝ) • w r) * g u.val
          ∂μ.toSphere := by
      apply integral_congr_ae
      filter_upwards with u
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      have hu : ‖u.val‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using u.property
      rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one, hg r hr, pow_add]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    _ = _ := integral_const_mul _ _
