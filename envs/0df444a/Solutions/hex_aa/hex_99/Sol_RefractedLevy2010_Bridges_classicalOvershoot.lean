-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalOvershoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:05:06.509951+00:00
-- url     : https://prove2.me/submissions/79f3fcee-1879-49b2-9473-958ee6551d8f

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_90.hex_6e.Thm_RefractedLevy2010_Bridges_classicalProcessGeometry
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
import Theorems.hex_22.hex_63.Thm_RefractedLevy2010_Bridges_classicalBVNoCreep
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_35.hex_f6.Thm_RefractedLevy2010_Bridges_strictDownJumpDensity
import Theorems.hex_5d.hex_69.Thm_RefractedLevy2010_Bridges_noZeroLandingInBand
import Theorems.hex_ad.hex_5c.Thm_RefractedLevy2010_Bridges_finiteMarkRewardConversion

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ∈ Icc 0 a, ∀ f g : ℝ → ℝ,
      Measurable f → Measurable g →
      (∀ y, 0 ≤ f y ∧ 0 ≤ g y) →
      (∃ M : ℝ, ∀ y, f y ≤ M ∧ g y ≤ M) →
      (X.BoundedVariation ∨ f 0 * g 0 = 0) →
      let U := baseProcess X x
      (∫ ω, if lower U 0 ω < upper U a ω then
        Real.exp (-q*(lower U 0 ω).toReal) *
          f (U (lower U 0 ω).toNNReal ω) *
          g (leftValue U (lower U 0 ω).toNNReal ω) else 0 ∂P) =
        ∫ y in Icc 0 a, (∫ s in Iio (-y), f (y+s) * g y ∂X.ν) *
          baseDensity W a x y := by
  classical
  letI := X.isProbability
  intro x hx f g hf hg hfg hBound hB
  obtain ⟨M,hM⟩ := hBound
  let U := baseProcess X x
  let l := lower U 0
  let u := upper U a
  let τ (ω : Ω) := min (l ω) (u ω)
  let d := baseDensity W a x
  obtain ⟨hU,hReg,hU0,hPre,hΔm,hΔ⟩ := RefractedLevy2010.Bridges.classicalProcessGeometry X x
  have hν : IsLevyMeasure X.ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI : SigmaFinite X.ν := hν.sigmaFinite
  letI : SFinite (X.ν.restrict (Iio (0 : ℝ))) := inferInstance
  have hL := (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hReg 0).2
  have hUp := (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hReg a).1
  have hStop : IsStoppingTime 𝓕 τ := hL.min hUp
  have hLm : Measurable l := hL.measurable.mono hL.measurableSpace_le le_rfl
  have hUm : Measurable u := hUp.measurable.mono hUp.measurableSpace_le le_rfl
  have hD : HasDensity P U q τ d := RefractedLevy2010.Bridges.classicalBandDensity X hX q hq W hW a ha x hx
  have hInit (ω : Ω) : 0 ≤ U 0 ω := by
    rw [show U 0 ω = x from hU0 ω]
    exact hx.1
  have H := RefractedLevy2010.Bridges.strictDownJumpDensity X U hU hReg a ha
    hInit (Eventually.of_forall hΔ) q d hD f g hf hg hfg
  have hNoLand := RefractedLevy2010.Bridges.noZeroLandingInBand X U hU hReg τ hStop q d hD hΔm (Eventually.of_forall hΔ)
  let A : Set Ω := {ω | l ω < u ω}
  let Pay (ω : Ω) : ℝ := if l ω < u ω then
    Real.exp (-q*(l ω).toReal) * f (U (l ω).toNNReal ω) * g (leftValue U (l ω).toNNReal ω) else 0
  let PayStrict (ω : Ω) : ℝ≥0∞ := if l ω < u ω ∧ U (l ω).toNNReal ω < 0 then
    ENNReal.ofReal (Real.exp (-q*(l ω).toReal)*f (U (l ω).toNNReal ω)*
      g (leftValue U (l ω).toNNReal ω)) else 0
  have hE : ∀ᵐ ω ∂P, ENNReal.ofReal (Pay ω) = PayStrict ω := by
    rcases hB with hBV|hC
    · filter_upwards [RefractedLevy2010.Bridges.classicalBVNoCreep X hX hBV a x ha hx] with ω hω
      by_cases hlt : l ω < u ω
      · have hfin : l ω ≠ ⊤ := (hlt.trans_le le_top).ne
        have ht : ((l ω).toNNReal : ℝ≥0∞) = l ω := ENNReal.coe_toNNReal hfin
        have hb := RefractedLevy2010.Bridges.finiteRuinAtBoundary U ω (hReg.2.1 ω)
          (hInit ω) (l ω).toNNReal ht.symm
        have hneg : U (l ω).toNNReal ω < 0 := lt_of_le_of_ne hb.1 (hω hlt)
        simp [Pay,PayStrict,hlt,hneg]
      · simp [Pay,PayStrict,hlt]
    · filter_upwards [hNoLand] with ω hω
      by_cases hlt : l ω < u ω
      · have hfin : l ω ≠ ⊤ := (hlt.trans_le le_top).ne
        have ht : ((l ω).toNNReal : ℝ≥0∞) = l ω := ENNReal.coe_toNNReal hfin
        have hb := RefractedLevy2010.Bridges.finiteRuinAtBoundary U ω (hReg.2.1 ω)
          (hInit ω) (l ω).toNNReal ht.symm
        rcases lt_or_eq_of_le hb.1 with htt | htt
        · simp [Pay,PayStrict,hlt,htt]
        · have hl0 : leftValue U (l ω).toNNReal ω = 0 := by
            by_cases hz : (l ω).toNNReal = 0
            · simpa [leftValue,hz] using htt
            · have hno := hω (l ω).toNNReal (pos_iff_ne_zero.mpr hz)
                (ht.trans_le (le_min le_rfl hlt.le))
              have he : U (l ω).toNNReal ω-leftValue U (l ω).toNNReal ω = 0 := by
                by_contra hne
                exact hno hne htt
              linarith
          simp [Pay,PayStrict,hlt,htt,hl0,mul_assoc,hC]
      · simp [Pay,PayStrict,hlt]
  have hTm : Measurable (fun ω => (l ω).toNNReal) := ENNReal.measurable_toNNReal.comp hLm
  have hPayM : Measurable Pay :=
    (((measurable_const.mul (hLm.ennreal_toReal)).exp.mul
      (hf.comp (hReg.1.comp (hTm.prodMk measurable_id)))).mul
      (hg.comp (hPre.comp (hTm.prodMk measurable_id)))).ite
      (measurableSet_lt hLm hUm) measurable_const
  have hPayPos (ω : Ω) : 0 ≤ Pay ω := by
    by_cases h : l ω < u ω
    · dsimp only [Pay]
      rw [if_pos h]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hfg _).1) (hfg _).2
    · dsimp only [Pay]
      rw [if_neg h]
  have hM0 := (hfg 0).1.trans (hM 0).1
  have hPayI : Integrable Pay P := (integrable_const (M*M)).mono hPayM.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hPayPos ω),Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hM0 hM0)]
      by_cases h : l ω < u ω
      · have he' : Real.exp (-q*(l ω).toReal) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
        rw [show Pay ω = _ from if_pos h]
        have he'' : Real.exp (-q*(l ω).toReal) * f (U (l ω).toNNReal ω) ≤ M := by
          simpa only [one_mul] using mul_le_mul he' (hM (U (l ω).toNNReal ω)).1
            (hfg (U (l ω).toNNReal ω)).1 zero_le_one
        exact mul_le_mul he'' (hM _).2 (hfg _).2 hM0
      · rw [show Pay ω = 0 from if_neg h]
        positivity)
  have hHS : (∫⁻ ω, PayStrict ω ∂P) = _ := H
  have hENN := ofReal_integral_eq_lintegral_ofReal hPayI (Eventually.of_forall hPayPos)
  rw [lintegral_congr_ae hE,hHS] at hENN
  let F (y : ℝ) := (∫ z in Iio (-y), f (y+z)*g y ∂X.ν) * d y
  have hD0 : ∀ y ∉ Icc (0 : ℝ) a, d y = 0 := by
    intro y hy
    have hn : ¬ (0 ≤ y ∧ y ≤ a) := hy
    simp only [d,baseDensity,if_neg hn]
  obtain ⟨_,_,hFp,hIntegral⟩ :=
    RefractedLevy2010.Bridges.finiteMarkRewardConversion X.ν hν a d f g hD.1 hD.2.1 hD0 hf hg hfg M hM
  have hfin : (∫⁻ y, ENNReal.ofReal (d y) *
      (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂X.ν)) < ⊤ := by
    rw [← hENN]
    exact ENNReal.ofReal_lt_top
  rw [hIntegral hfin] at hENN
  have Hreal := congrArg ENNReal.toReal hENN
  have hNonL : 0 ≤ ∫ ω, Pay ω ∂P := integral_nonneg hPayPos
  have hNonR : 0 ≤ ∫ y in Icc (0 : ℝ) a, F y :=
    integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hFp)
  simpa only [ENNReal.toReal_ofReal hNonL,ENNReal.toReal_ofReal hNonR,Pay,l,u,F,d] using Hreal
