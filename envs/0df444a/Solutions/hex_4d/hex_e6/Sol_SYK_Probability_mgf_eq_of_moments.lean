-- Prove2me | solution 1 for SYK.Probability.mgf_eq_of_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:32.127914+00:00
-- url     : https://prove2.me/submissions/2ffd7030-f98f-4b9a-896b-d94a8fa41da3

module
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability
namespace SYK.Probability
theorem _root_.solution {μ ν : Measure ℝ}
    (hμ : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ = ∫ x : ℝ, x ^ n ∂ν) :
    mgf id μ = mgf id ν := by
  have hsetμ : integrableExpSet id μ = Set.univ := by
    ext t
    simp [integrableExpSet, hμ t]
  have hsetν : integrableExpSet id ν = Set.univ := by
    ext t
    simp [integrableExpSet, hν t]
  have hcoeff : (fun n : ℕ => (∫ x : ℝ, x ^ n ∂μ) / (n.factorial : ℝ)) =
      (fun n : ℕ => (∫ x : ℝ, x ^ n ∂ν) / (n.factorial : ℝ)) := by
    funext n
    rw [hmom]
  have hseriesμ := hasFPowerSeriesAt_mgf (X := id) (μ := μ)
    (v := 0) (by simp [hsetμ])
  have hseriesν := hasFPowerSeriesAt_mgf (X := id) (μ := ν)
    (v := 0) (by simp [hsetν])
  simp only [id_eq, zero_mul, Real.exp_zero, mul_one] at hseriesμ hseriesν
  rw [hcoeff] at hseriesμ
  have hlocal : mgf id μ =ᶠ[nhds 0] mgf id ν := by
    filter_upwards [hseriesμ.eventually_hasSum_sub,
      hseriesν.eventually_hasSum_sub] with t htμ htν
    exact htμ.unique htν
  have hanμ : AnalyticOnNhd ℝ (mgf id μ) Set.univ := by
    simpa [hsetμ] using (analyticOnNhd_mgf (X := id) (μ := μ))
  have hanν : AnalyticOnNhd ℝ (mgf id ν) Set.univ := by
    simpa [hsetν] using (analyticOnNhd_mgf (X := id) (μ := ν))
  exact hanμ.eq_of_eventuallyEq hanν hlocal
end SYK.Probability
