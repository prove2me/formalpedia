-- Prove2me | solution 1 for Kyprianou.Ch02.finiteRegionPoissonCadlagFromFiniteSupportV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T09:46:46.307308+00:00
-- url     : https://prove2.me/submissions/d207f30f-592a-48f5-bd4d-ec5206a5175c

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_d1.hex_7f.Thm_Kyprianou_Ch02_finiteRegionPoissonLocallyFiniteStepRepresentationV1
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch02_cadlagOfLocallyFiniteStepRepresentationV1
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hfinite : ν B < ⊤)
    (hSupport : ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ s : Finset (ℝ × ℝ),
      N.N ω ((Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) \ (s : Set (ℝ × ℝ))) = 0) :
    ∀ᵐ ω ∂P, ProbabilityTheory.IsCadlag (fun (t : ℝ≥0) => ∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) := by
  have hlocal := Kyprianou.Ch02.finiteRegionPoissonLocallyFiniteStepRepresentationV1
    P ν N B hB hfinite hSupport
  filter_upwards [hlocal] with ω hω
  exact Kyprianou.Ch02.cadlagOfLocallyFiniteStepRepresentationV1
    (fun (t : ℝ≥0) => ∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) hω
