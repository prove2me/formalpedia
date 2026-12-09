-- Prove2me | solution 1 for Noba2021.Bridges.finitePositivePoissonLevyProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:52.088912+00:00
-- url     : https://prove2.me/submissions/4beb550c-d4ec-4d78-8670-a27b42b6694d

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Theorems.hex_38.hex_df.Thm_Kyprianou_finiteRegionPoissonIntegralCh02V3
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν] (hfin : ν (Ioi 0)<⊤)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    let J (t : ℝ≥0) (ω : Ω) :=
      ∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ), z.2 ∂N.N ω
    IsLevyProcess J P ∧ (∀ t, Measurable (J t)) ∧
    ∀ t ξ, charFun (P.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂ν)) := by
  obtain ⟨hJ,hJc⟩ := Kyprianou.finiteRegionPoissonIntegralCh02V3 P ν N (Ioi (0:ℝ)) measurableSet_Ioi hfin
  refine ⟨hJ,?_,hJc⟩
  intro t
  let B := Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ)
  let f (z : ℝ × ℝ) := B.indicator (fun p => ENNReal.ofReal p.2) z
  have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioi
  have hf : Measurable f := measurable_snd.ennreal_ofReal.indicator hB
  have hN : Measurable N.N := Measure.measurable_of_measurable_coe _ (fun s hs => N.measurable_eval hs)
  have he (ω : Ω) : (∫ z in B, z.2 ∂N.N ω) = (∫⁻ z, f z ∂N.N ω).toReal := by
    change (∫ z in B, z.2 ∂N.N ω)=(∫⁻ z, B.indicator (fun p => ENNReal.ofReal p.2) z ∂N.N ω).toReal
    rw [lintegral_indicator hB]
    exact integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem hB).mono (fun z hz => hz.2.le))
      measurable_snd.aestronglyMeasurable
  have hEq : (fun ω => ∫ z in B, z.2 ∂N.N ω) = (fun ω => (∫⁻ z, f z ∂N.N ω).toReal) := funext he
  change Measurable (fun ω => ∫ z in B, z.2 ∂N.N ω)
  rw [hEq]
  exact ((Measure.measurable_lintegral hf).comp hN).ennreal_toReal
