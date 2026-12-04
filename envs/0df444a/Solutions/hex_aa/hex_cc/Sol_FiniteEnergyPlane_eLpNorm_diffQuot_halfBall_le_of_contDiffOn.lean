-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_diffQuot_halfBall_le_of_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T10:28:09.608306+00:00
-- url     : https://prove2.me/submissions/ffcb2579-6b4b-46a7-901c-d0f4eab71b66

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_1a.hex_3b.Thm_JHolomorphic_eLpNorm_segment_average_le
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal

theorem eLpNorm_diffQuot_halfBall_le_of_contDiffOn_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : ℝ≥0∞) (hq : 1 ≤ q) (u : ℂ → E) (c : ℂ)
    (ρ h : ℝ) (hh : h ≠ 0)
    (hu : ContDiffOn ℝ 1 u (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) :
    eLpNorm (fun z => h⁻¹ • (u (z + h) - u z)) q
        (volume.restrict (ball c ρ ∩ {z : ℂ | 0 < z.im})) ≤
      eLpNorm (fun z => fderiv ℝ u z 1) q
        (volume.restrict (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) := by
  set W := ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im} with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hWm : MeasurableSet W := hWo.measurableSet
  set D := ball c ρ ∩ {z : ℂ | 0 < z.im} with hD
  have hDm : MeasurableSet D :=
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).measurableSet
  set G : ℂ → E := W.indicator (fun z => fderiv ℝ u z 1) with hG
  have hGm : StronglyMeasurable G := by
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    exact ((measurable_fderiv_apply_const ℝ u (1 : ℂ)).stronglyMeasurable).indicator hWm
  set a : ℂ := (h : ℂ) with ha
  have hna : ‖a‖ = |h| := by rw [ha, Complex.norm_real, Real.norm_eq_abs]
  have hfd : ContinuousOn (fderiv ℝ u) W :=
    hu.continuousOn_fderiv_of_isOpen hWo le_rfl
  -- the segment stays in `W`
  have hseg : ∀ z ∈ D, ∀ t ∈ Icc (0:ℝ) 1, z + (t:ℂ) * a ∈ W := by
    intro z hz t ht
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      have h1 : dist (z + (t:ℂ) * a) z ≤ |h| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hna, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg h, ht.2]
      linarith [dist_triangle (z + (t:ℂ) * a) z c, mem_ball.1 hz.1]
    · simp only [mem_setOf_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, ha, mul_zero, zero_mul, add_zero]
      exact hz.2
  have hpt : ∀ z ∈ D, h⁻¹ • (u (z + h) - u z) = ∫ t in (0:ℝ)..1, G (z + (t:ℂ) * a) := by
    intro z hz
    have hderiv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => u (z + (t:ℂ) * a))
        (h • G (z + (t:ℂ) * a)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hm := hseg z hz t ht
      have hdiff : DifferentiableAt ℝ u (z + (t:ℂ) * a) :=
        (hu.differentiableOn one_ne_zero _ hm).differentiableAt (hWo.mem_nhds hm)
      have hl : HasDerivAt (fun t : ℝ => z + (t:ℂ) * a) a t := by
        have h1 : HasDerivAt (fun s : ℝ => ((s:ℝ):ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        have h2 := HasDerivAt.const_add z (h1.mul_const a)
        simpa using h2
      have hval : h • G (z + (t:ℂ) * a) = fderiv ℝ u (z + (t:ℂ) * a) a := by
        rw [hG, indicator_of_mem hm, ha]
        have : (h : ℂ) = h • (1 : ℂ) := by simp
        rw [this, map_smul]
      rw [hval]
      exact hdiff.hasFDerivAt.comp_hasDerivAt t hl
    have hcont : ContinuousOn (fun t : ℝ => h • G (z + (t:ℂ) * a)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have e : EqOn (fun t : ℝ => h • G (z + (t:ℂ) * a))
          (fun t : ℝ => h • fderiv ℝ u (z + (t:ℂ) * a) 1) (Icc 0 1) := by
        intro t ht; simp only [hG, indicator_of_mem (hseg z hz t ht)]
      refine ContinuousOn.congr ?_ e
      refine ContinuousOn.const_smul ?_ h
      refine ContinuousOn.clm_apply ?_ continuousOn_const
      refine hfd.comp ?_ (fun t ht => hseg z hz t ht)
      exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hF
    rw [intervalIntegral.integral_smul] at hF
    rw [← ha, ← hF, inv_smul_smul₀ hh]
  have hae : (fun z => h⁻¹ • (u (z + h) - u z)) =ᵐ[volume.restrict D]
      fun z => ∫ t in (0:ℝ)..1, G (z + (t:ℂ) * a) :=
    ae_restrict_of_forall_mem hDm hpt
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (fun z => ∫ t in (0:ℝ)..1, G (z + (t:ℂ) * a)) q (volume.restrict D)
      ≤ eLpNorm (fun z => ∫ t in (0:ℝ)..1, G (z + (t:ℂ) * a)) q (volume.restrict (ball c ρ)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    _ ≤ eLpNorm G q (volume.restrict (ball c (ρ + ‖a‖))) :=
        JHolomorphic.eLpNorm_segment_average_le hGm hq a c ρ
    _ = eLpNorm (fun z => fderiv ℝ u z 1) q (volume.restrict W) := by
        rw [hna, hG, eLpNorm_indicator_eq_eLpNorm_restrict hWm,
          Measure.restrict_restrict hWm, inter_eq_left.2 inter_subset_left]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : ℝ≥0∞) (hq : 1 ≤ q) (u : ℂ → E) (c : ℂ)
    (ρ h : ℝ) (hh : h ≠ 0)
    (hu : ContDiffOn ℝ 1 u (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) :
    eLpNorm (fun z => h⁻¹ • (u (z + h) - u z)) q
        (volume.restrict (ball c ρ ∩ {z : ℂ | 0 < z.im})) ≤
      eLpNorm (fun z => fderiv ℝ u z 1) q
        (volume.restrict (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) :=
  FiniteEnergyPlane.eLpNorm_diffQuot_halfBall_le_of_contDiffOn_aux q hq u c ρ h hh hu
