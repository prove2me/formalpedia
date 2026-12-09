-- Prove2me | solution 1 for Kyprianou.Ch02.finiteRegionPRMIntegerValuedAllNaturalWindowsV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T05:19:00.635143+00:00
-- url     : https://prove2.me/submissions/2bb8cb73-48fd-4a5f-90a7-f660a81c523f

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_5a.hex_be.Def_LevyStochCalc_Probability_IntegerValuedMeasure_F000
import Theorems.hex_c9.hex_99.Thm_LevyStochCalc_Poisson_ae_isIntegerValued_restrict_kls
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℕ,
      LevyStochCalc.Probability.IsIntegerValued
        ((N.N ω).restrict (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B)) := by
  rw [MeasureTheory.ae_all_iff]
  intro T
  have hRm : MeasurableSet (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) :=
    MeasurableSet.prod measurableSet_Ioc hB
  -- Lebesgue mass of the time window `(0, T]` is `T`.
  have hvol : (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioc (0 : ℝ) (T : ℝ))
      = (T : ℝ≥0∞) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun x hx => hx.1.le), Real.volume_Ioc]
    simp
  -- The reference intensity of the window is `T * ν B`, hence finite.
  have hfin : LevyStochCalc.Poisson.referenceIntensity ν
      (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) ≠ ⊤ := by
    have h1 : LevyStochCalc.Poisson.referenceIntensity ν
        (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) = (T : ℝ≥0∞) * ν B := by
      unfold LevyStochCalc.Poisson.referenceIntensity
      rw [MeasureTheory.Measure.prod_prod, hvol]
    rw [h1]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) hfinite.ne
  exact LevyStochCalc.Poisson.ae_isIntegerValued_restrict_kls N hRm hfin
