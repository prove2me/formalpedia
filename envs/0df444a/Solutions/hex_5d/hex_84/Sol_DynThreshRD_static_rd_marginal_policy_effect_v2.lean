-- Prove2me | solution 1 for DynThreshRD.static_rd_marginal_policy_effect_v2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:51:35.76417+00:00
-- url     : https://prove2.me/submissions/b73e63cc-e4d4-4e34-affb-1dbcfe80e98c

import Definitions.hex_a2.hex_41.Def_DynThreshRD_StaticRD

set_option autoImplicit false

open MeasureTheory Filter Set DynThreshRD
open scoped Topology

private lemma mz : Measurable runZ := measurable_snd.comp measurable_snd

private lemma tail_deriv {ν : Measure (ℝ × ℝ × ℝ)} {w : ℝ × ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} {c : ℝ} (hw : Integrable w ν) (hg : Measurable g) (hc : ContinuousAt g c)
    (h : ∀ B : Set ℝ, MeasurableSet B → ∫ p in runZ ⁻¹' B, w p ∂ν = ∫ z in B, g z) :
    HasDerivAt (fun x => ∫ p in runZ ⁻¹' Ici x, w p ∂ν) (-g c) c := by
  let F := fun x => ∫ p in runZ ⁻¹' Ici x, w p ∂ν
  have diff (x y : ℝ) (hxy : x ≤ y) : F x = (∫ z in Ioc x y, g z) + F y := by
    have hd : Disjoint (runZ ⁻¹' Ico x y) (runZ ⁻¹' Ici y) :=
      disjoint_left.mpr fun _ hp hq => hp.2.not_ge hq
    unfold F
    rw [← Ico_union_Ici_eq_Ici hxy, preimage_union,
      setIntegral_union hd (mz measurableSet_Ici) hw.integrableOn hw.integrableOn,
      h _ measurableSet_Ico, integral_Ico_eq_integral_Ioc]
  change HasDerivAt F _ _
  have eq : F = fun x => F c - ∫ z in c..x, g z := by
    funext x
    rcases le_total c x with hcx | hxc
    · rw [intervalIntegral.integral_of_le hcx]; linarith [diff c x hcx]
    · rw [intervalIntegral.integral_of_ge hxc]; linarith [diff x c hxc]
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_sub _

theorem solution (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (f μ0 μ1 : ℝ → ℝ) (c : ℝ)
    (hfm : Measurable f) (hμ0m : Measurable μ0) (hμ1m : Measurable μ1)
    (hf : IsZDensity ν f) (hfc : ContinuousAt f c) (hfpos : 0 < f c)
    (hμ0 : IsCondResponse ν f false μ0) (hμ1 : IsCondResponse ν f true μ1)
    (hμ0c : ContinuousAt μ0 c) (hμ1c : ContinuousAt μ1 c) :
    HasDerivAt (staticValue ν) (-(μ1 c - μ0 c) * f c) c ∧
    HasDerivAt (staticTreatRate ν) (-f c) c ∧
    staticTauRD c μ0 μ1 = deriv (staticValue ν) c / deriv (staticTreatRate ν) c ∧
    deriv (staticTreatRate ν) c = -f c := by
  have h0 := tail_deriv hμ0.1 (hμ0m.mul hfm) (hμ0c.mul hfc) hμ0.2
  have h1 := tail_deriv hμ1.1 (hμ1m.mul hfm) (hμ1c.mul hfc) hμ1.2
  have hv : HasDerivAt (staticValue ν) (-(μ1 c - μ0 c) * f c) c := by
    have he : staticValue ν = fun x => (∫ p, potY false p ∂ν) +
        ((∫ p in runZ ⁻¹' Ici x, potY true p ∂ν) - ∫ p in runZ ⁻¹' Ici x, potY false p ∂ν) := by
      funext x
      have hm : MeasurableSet (runZ ⁻¹' Ici x) := mz measurableSet_Ici
      rw [← integral_indicator hm, ← integral_indicator hm,
        ← integral_sub (hμ1.1.indicator hm) (hμ0.1.indicator hm)]
      erw [← integral_add hμ0.1 ((hμ1.1.indicator hm).sub (hμ0.1.indicator hm))]
      unfold staticValue
      apply integral_congr_ae
      filter_upwards with p
      by_cases hx : x ≤ runZ p <;> simp [Set.indicator, hx, Pi.sub_apply]
    rw [he, show -(μ1 c - μ0 c) * f c = -(μ1 c * f c) - -(μ0 c * f c) by ring]
    exact (h1.sub h0).const_add _
  have ht : HasDerivAt (staticTreatRate ν) (-f c) c := by
    have he : staticTreatRate ν = fun x => ∫ _ in runZ ⁻¹' Ici x, (1 : ℝ) ∂ν := by
      funext x
      rw [← integral_indicator (mz measurableSet_Ici)]
      rfl
    rw [he]
    apply tail_deriv (integrable_const _) hfm hfc
    intro B hB
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, ← Measure.map_apply mz hB,
      hf.2, withDensity_apply _ hB, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ hf.1) hfm.aestronglyMeasurable]
  refine ⟨hv, ht, ?_, ht.deriv⟩
  rw [staticTauRD, (hμ1c.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq,
    (hμ0c.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq, hv.deriv, ht.deriv]
  field_simp
