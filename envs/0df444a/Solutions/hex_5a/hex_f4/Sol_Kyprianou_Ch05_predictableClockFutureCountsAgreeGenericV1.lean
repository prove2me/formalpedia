-- Prove2me | solution 1 for Kyprianou.Ch05.predictableClockFutureCountsAgreeGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:27:37.275829+00:00
-- url     : https://prove2.me/submissions/1472f31c-e795-434d-a96b-77f55f9118a2

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

/-- Generic mark-space extension: predictableClockFutureCountsAgree. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (i : NNReal) (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hA : MeasurableSet[F i] A) :
    (∫⁻ w, N.N w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' Set.Ioi i) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' Set.Ioi i) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by
  classical
  have he : Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' Set.Ioi i =
      Set.Ioc (i : Real) (t : Real) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hs0, hst⟩, his⟩
      have hc : (i : Real) < (s.toNNReal : Real) := by exact_mod_cast his
      rw [Real.coe_toNNReal _ hs0] at hc
      exact ⟨hc, hst⟩
    · rintro ⟨his, hst⟩
      have hs0 : 0 ≤ s := i.2.trans his.le
      refine ⟨⟨hs0, hst⟩, ?_⟩
      have hc : (i : Real) < (s.toNNReal : Real) := by rwa [Real.coe_toNNReal _ hs0]
      exact_mod_cast hc
  rw [he]
  by_cases hit : i ≤ t
  · rw [hRect i t (B ∩ C) A hit (hB.inter hC) hA]
    have hg : Measurable (A.indicator (fun _ => (1 : ENNReal))) :=
      measurable_const.indicator (F.le i _ hA)
    have hI : (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w ∂P) = P A :=
      lintegral_indicator_one (F.le i _ hA)
    rw [lintegral_const_mul _ hg, hI]
  · have hreal : ¬ (i : Real) ≤ (t : Real) := by exact_mod_cast hit
    have hempty : Set.Ioc (i : Real) (t : Real) = ∅ := by
      ext s
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false]
      exact iff_false_intro (fun hs => hreal (hs.1.le.trans hs.2))
    simp [hempty]
