-- Prove2me | solution 1 for BoundedRandDistortion.corollary_3_6_ks_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:29:19.542933+00:00
-- url     : https://prove2.me/submissions/3cda7fe8-5340-49d8-a8f4-ee4355a8a351

import Definitions.hex_71.hex_19.Def_BoundedRandDistortion_ksDeviation
import Theorems.hex_e5.hex_aa.Thm_OfflineCensoredPricing_Identifiability_lemma_A_2

open BoundedRandDistortion MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

private theorem gaussian_tail_integral (b : ℝ) (hb : 0 < b) :
    (∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (2 * Real.exp (-(b*t^2)))) =
    ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  have h : IntegrableOn (fun t : ℝ => 2 * Real.exp (-b * t^2)) (Set.Ioi (0:ℝ)) :=
    ((integrable_exp_neg_mul_sq hb).const_mul 2).integrableOn
  simp only [← neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal h
    (Filter.Eventually.of_forall (fun t => mul_nonneg (by norm_num) (Real.exp_pos _).le)),
    integral_const_mul, integral_gaussian_Ioi]
  ring_nf

private theorem tail_domination {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hall : ∀ t : ℝ, 0 < t → μ {s | t < f s} ≤ ENNReal.ofReal (2 * Real.exp (-(b*t^2)))) :
    (∫⁻ s, ENNReal.ofReal (f s) ∂μ) ≤ ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  rw [← iSup_lintegral_measurable_le_eq_lintegral]
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hgf => ?_
  have hfin (s : Ω) : g s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgf s)
  have he : g = fun s => ENNReal.ofReal (g s).toReal :=
    funext fun s => (ENNReal.ofReal_toReal (hfin s)).symm
  calc
    _ = ∫⁻ s, ENNReal.ofReal (g s).toReal ∂μ := congrArg (lintegral μ) he
    _ = ∫⁻ t in Set.Ioi (0:ℝ), μ {s | t < (g s).toReal} :=
      lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        hg.ennreal_toReal.aemeasurable
    _ ≤ ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (2 * Real.exp (-(b*t^2))) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      refine le_trans (measure_mono ?_) (hall t ht)
      intro s hs
      have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgf s)
      rw [ENNReal.toReal_ofReal'] at hu
      exact (lt_max_iff.mp (lt_of_lt_of_le hs hu)).resolve_right (not_lt_of_ge (Set.mem_Ioi.mp ht).le)
    _ = _ := gaussian_tail_integral b hb

theorem solution (q : ℕ) (hq : 1 ≤ q) :
    ksDeviation q ≤ ENNReal.ofReal (Real.sqrt (Real.pi / (2 * (q : ℝ)))) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)
  have : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Icc]
  have hc (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : cdf μ x = x := by
    have he : Set.Iic x ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 x := by
      ext a
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
    rw [cdf_eq_real, measureReal_def, show μ = _ from rfl, Measure.restrict_apply measurableSet_Iic,
      he, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]
  let F (s : Fin q → ℝ) := sSup ((fun r => |empiricalCDF s r - r|) '' Set.Icc (0:ℝ) 1)
  have hpos : 0 < 2 * (q:ℝ) := by positivity
  unfold ksDeviation
  rw [volume_pi, Measure.restrict_pi_pi]
  apply tail_domination (Measure.pi (fun _ : Fin q => μ)) F _ hpos
  intro t ht
  refine le_trans (measure_mono ?_) (OfflineCensoredPricing.Identifiability.lemma_A_2 μ q ht)
  intro s hs
  change t < sSup ((fun r => |empiricalCDF s r - r|) '' Set.Icc (0:ℝ) 1) at hs
  by_contra hn
  apply hs.not_ge
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr zero_le_one).image _
  · rintro _ ⟨r, hr, rfl⟩
    apply le_of_not_gt
    intro hh
    apply hn
    refine ⟨r, ?_⟩
    rw [hc r hr]
    exact hh
