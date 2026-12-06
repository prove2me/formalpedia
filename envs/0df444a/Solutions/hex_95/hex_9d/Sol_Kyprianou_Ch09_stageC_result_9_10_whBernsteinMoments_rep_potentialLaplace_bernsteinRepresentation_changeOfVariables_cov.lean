-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T18:30:50.265335+00:00
-- url     : https://prove2.me/submissions/f543645a-46e2-4af6-905c-073facf1e580

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ (γ : Measure ℝ) (x : ℝ),
    γ (Set.Icc 0 1)ᶜ = 0 → 0 < x →
    IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ →
    (Measure.map (fun u => -Real.log u)
      ((γ.restrict (Set.Ioi 0)).withDensity (fun u => ENNReal.ofReal (u⁻¹)))) (Set.Iio 0) = 0 ∧
    ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂(Measure.map (fun u => -Real.log u)
      ((γ.restrict (Set.Ioi 0)).withDensity (fun u => ENNReal.ofReal (u⁻¹)))) =
      ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  intro γ x hγ hx hint
  set d : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u⁻¹) with hd_def
  set ν : Measure ℝ := (γ.restrict (Set.Ioi 0)).withDensity d with hν_def
  set σ : Measure ℝ := Measure.map (fun u => -Real.log u) ν with hσ_def
  have hlog_meas : Measurable (fun u : ℝ => -Real.log u) := Real.measurable_log.neg
  have hdmeas : Measurable d := by
    rw [hd_def]
    first
      | measurability
      | fun_prop
      | exact ENNReal.measurable_ofReal.comp (by measurability)
  have hgmeas : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-x * -Real.log u))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul Real.measurable_log.neg))
  -- Part 1: σ (Iio 0) = 0
  have hpre : γ ((fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0) = 0 := by
    apply measure_mono_null _ hγ
    intro u hu humem
    simp only [Set.mem_preimage, Set.mem_Iio] at hu
    have hlog : Real.log u ≤ 0 := Real.log_nonpos humem.1 humem.2
    linarith
  have hνac : ν ≪ γ := by
    rw [hν_def]
    exact (MeasureTheory.withDensity_absolutelyContinuous _ _).trans
      Measure.absolutelyContinuous_restrict
  have h1 : σ (Set.Iio 0) = 0 := by
    rw [hσ_def, Measure.map_apply hlog_meas measurableSet_Iio]
    exact hνac hpre
  refine ⟨h1, ?_⟩
  -- Part 2: the integral identity
  have hae : ∀ᵐ t ∂σ, t ∈ Set.Ici (0 : ℝ) :=
    Filter.eventually_of_mem ((MeasureTheory.mem_ae_iff).mpr (by rwa [Set.compl_Ici]))
      (fun t ht => ht)
  have stepA : ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ
      = ∫ t, Real.exp (-x * t) ∂σ := by
    show ∫ t, Real.exp (-x * t) ∂(σ.restrict (Set.Ici (0 : ℝ))) = ∫ t, Real.exp (-x * t) ∂σ
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  have hFsm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-x * t)) σ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have stepB : ∫ t, Real.exp (-x * t) ∂σ
      = ∫ u, Real.exp (-x * (-Real.log u)) ∂ν := by
    rw [hσ_def]
    exact MeasureTheory.integral_map hlog_meas.aemeasurable hFsm
  have hseteq : Set.Ioi (0 : ℝ) =ᵐ[γ] Set.Ioc 0 1 := by
    rw [Filter.eventuallyEq_set, MeasureTheory.ae_iff]
    apply measure_mono_null _ hγ
    intro u hu humem
    simp only [Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ioc] at hu
    exact hu ⟨fun h => ⟨h, humem.2⟩, fun h => h.1⟩
  have stepC : ∫ u, Real.exp (-x * (-Real.log u)) ∂ν
      = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
    have hGnn : ∀ᵐ u ∂ν, (0 : ℝ) ≤ Real.exp (-x * (-Real.log u)) :=
      Filter.Eventually.of_forall (fun u => (Real.exp_pos _).le)
    have hGsm : AEStronglyMeasurable (fun u : ℝ => Real.exp (-x * (-Real.log u))) ν :=
      (Real.measurable_exp.comp
        (measurable_const.mul Real.measurable_log.neg)).aestronglyMeasurable
    have hPnn : ∀ᵐ u ∂(γ.restrict (Set.Ioc 0 1)), (0 : ℝ) ≤ u ^ (x - 1) := by
      have hmem : ∀ᵐ u ∂(γ.restrict (Set.Ioc (0 : ℝ) 1)), u ∈ Set.Ioc (0 : ℝ) 1 :=
        MeasureTheory.ae_restrict_mem measurableSet_Ioc
      exact hmem.mono (fun u hu => Real.rpow_nonneg hu.1.le _)
    have hPsm : AEStronglyMeasurable (fun u : ℝ => u ^ (x - 1)) (γ.restrict (Set.Ioc 0 1)) :=
      hint.aestronglyMeasurable
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hGnn hGsm,
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae hPnn hPsm]
    congr 1
    calc ∫⁻ u, ENNReal.ofReal (Real.exp (-x * (-Real.log u))) ∂ν
        = ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (u⁻¹)
            * ENNReal.ofReal (Real.exp (-x * (-Real.log u))) ∂γ := by
          rw [hν_def, MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hdmeas hgmeas]
          simp only [Pi.mul_apply, hd_def]
      _ = ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (u ^ (x - 1)) ∂γ := by
          apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have hu0 : 0 < u := hu
          show ENNReal.ofReal (u⁻¹) * ENNReal.ofReal (Real.exp (-x * -Real.log u))
            = ENNReal.ofReal (u ^ (x - 1))
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hu0.le)]
          congr 1
          have e1 : Real.exp (-x * -Real.log u) = Real.exp (Real.log u * x) := by
            congr 1; ring
          have e2 : u⁻¹ = Real.exp (-(Real.log u)) := by
            rw [Real.exp_neg, Real.exp_log hu0]
          rw [Real.rpow_def_of_pos hu0, e1, e2, ← Real.exp_add]
          congr 1; ring
      _ = ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (x - 1)) ∂γ :=
          MeasureTheory.setLIntegral_congr hseteq
  exact stepA.trans (stepB.trans stepC)

