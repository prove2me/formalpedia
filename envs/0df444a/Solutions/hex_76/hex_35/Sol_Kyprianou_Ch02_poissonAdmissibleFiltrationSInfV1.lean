-- Prove2me | solution 1 for Kyprianou.Ch02.poissonAdmissibleFiltrationSInfV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T12:37:21.425897+00:00
-- url     : https://prove2.me/submissions/f7fff756-be24-4f32-8c14-1aa693412700

import Mathlib
import Theorems.hex_ae.hex_37.Thm_Kyprianou_Ch02_poissonSInfAdaptedAndNullCompleteV1
import Theorems.hex_5a.hex_fe.Thm_Kyprianou_Ch02_poissonSInfRightContinuousV1
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (S : Set (Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)))
    (hS : ∀ G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω),
      G ∈ S → (∀ t u : ℝ≥0, u ≤ t → ∀ A : Set ℝ, MeasurableSet A →
      @Measurable Ω ℝ≥0∞ (G t) inferInstance
        (fun ω => N.N ω (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ A))) ∧
        (∀ t (U : Set Ω), MeasurableSet U → P U = 0 →
      @MeasurableSet Ω (G t) U) ∧ G.IsRightContinuous) :
    (∀ t u : ℝ≥0, u ≤ t → ∀ A : Set ℝ, MeasurableSet A →
      @Measurable Ω ℝ≥0∞ ((sInf S) t) inferInstance
        (fun ω => N.N ω (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ A))) ∧
    (∀ t (U : Set Ω), MeasurableSet U → P U = 0 →
      @MeasurableSet Ω ((sInf S) t) U) ∧
    (sInf S).IsRightContinuous := by
  have h := Kyprianou.Ch02.poissonSInfAdaptedAndNullCompleteV1 P ν N S hS
  have hrc := Kyprianou.Ch02.poissonSInfRightContinuousV1 P ν N S hS
  exact ⟨h.1, h.2, hrc⟩
