-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markMarginalEqOfTailLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:19:24.742184+00:00
-- url     : https://prove2.me/submissions/f35ab06a-a2ec-4f34-9120-5305420c9d9b

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Q : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure Q]
    (M1 M2 : Ω → NNReal) (hM1 : Measurable M1) (hM2 : Measurable M2)
    (lam : Real)
    (h1 : ∀ t : NNReal, Q {z | t < M1 z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (h2 : ∀ t : NNReal, Q {z | t < M2 z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (A : Set NNReal) (hA : MeasurableSet A) :
    Q {z | M1 z ∈ A} = Q {z | M2 z ∈ A} := by
  have hIoi : ∀ t : NNReal, Q.map M1 (Set.Ioi t) = Q.map M2 (Set.Ioi t) := by
    intro t
    have p1 : M1 ⁻¹' Set.Ioi t = {z | t < M1 z} := rfl
    have p2 : M2 ⁻¹' Set.Ioi t = {z | t < M2 z} := rfl
    rw [Measure.map_apply hM1 measurableSet_Ioi, Measure.map_apply hM2 measurableSet_Ioi,
      p1, p2, h1 t, h2 t]
  have hmap : Q.map M1 = Q.map M2 := by
    apply Measure.ext_of_generateFrom_of_cover (S := Set.range Set.Ioi) (T := {Set.univ})
    · have hb : NNReal.measurableSpace = borel NNReal := BorelSpace.measurable_eq
      rw [hb, borel_eq_generateFrom_Ioi]
    · exact Set.countable_singleton _
    · intro s hs t ht hne
      obtain ⟨a, rfl⟩ := hs
      obtain ⟨b, rfl⟩ := ht
      exact ⟨max a b, Set.Ioi_inter_Ioi.symm⟩
    · simp
    · intro t ht
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      rw [Measure.map_apply hM1 MeasurableSet.univ, Set.preimage_univ, measure_univ]
      exact ENNReal.one_ne_top
    · intro t ht s hs
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      simp only [Set.inter_univ]
      obtain ⟨a, rfl⟩ := hs
      exact hIoi a
    · intro t ht
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      rw [Measure.map_apply hM1 MeasurableSet.univ, Measure.map_apply hM2 MeasurableSet.univ,
        Set.preimage_univ, Set.preimage_univ, measure_univ]
  have c1 : Q (M1 ⁻¹' A) = Q {z | M1 z ∈ A} := rfl
  have c2 : Q (M2 ⁻¹' A) = Q {z | M2 z ∈ A} := rfl
  rw [← c1, ← c2, ← Measure.map_apply hM1 hA, ← Measure.map_apply hM2 hA, hmap]
