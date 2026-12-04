-- Prove2me | solution 1 for firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:58:49.069157+00:00
-- url     : https://prove2.me/submissions/2feb0374-28e1-4151-ba83-784809bd7868

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W : Type} [MeasurableSpace W] (R : Measure W)
    (N : W → Measure (NNReal × ExcursionMarkV2)) (T : W → WithTop NNReal) (J : W → Option ExcursionMarkV2)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I) (v : Nat → NNReal)
    (hw : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < T w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
        N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) :
    ∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
      ∃ H : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet H ∧
        {w | (t : WithTop NNReal) < T w ∧ J w ∈ C} =ᵐ[R] N ⁻¹' H := by
  classical
  let Z (t : NNReal) (B : Set ExcursionMarkV2) := {μ : Measure (NNReal × ExcursionMarkV2) | μ (Ioc 0 t ×ˢ B) = 0}
  have mz (t) (B) (hB : MeasurableSet B) : MeasurableSet (Z t B) :=
    (Measure.measurable_coe (measurableSet_Ioc.prod hB)) (measurableSet_singleton _)
  let race (B : Set ExcursionMarkV2) := ⋃ k : Nat, (Z (v k) (I ∩ B))ᶜ ∩ (Z (v k) (I ∩ Bᶜ))
  have mr (B) (hB : MeasurableSet B) : MeasurableSet (race B) :=
    MeasurableSet.iUnion fun k => ((mz _ _ (hI.inter hB)).compl).inter (mz _ _ (hI.inter hB.compl))
  have repr (C : Set (Option ExcursionMarkV2)) (hn : none ∉ C) : C = Option.some '' (Option.some ⁻¹' C) := by
    ext x; cases x <;> simp [hn]
  intro t C hC
  by_cases h : none ∈ C
  · let B := Option.some ⁻¹' Cᶜ
    have hB : MeasurableSet B := excursionSomeMeasurableEmbeddingV9.measurable hC.compl
    have ec : Cᶜ = Option.some '' B := repr Cᶜ (by simpa using h)
    refine ⟨Z t I ∩ (race B)ᶜ,(mz _ _ hI).inter (mr _ hB).compl,?_⟩
    filter_upwards [hw] with w hw
    apply propext
    change (_ ∧ _) ↔ (_ ∧ N w ∉ race B)
    refine and_congr (hw.1 t) ?_
    have e : J w ∈ Cᶜ ↔ N w ∈ race B := by
      rw [ec]
      simpa only [race,mem_iUnion,mem_inter_iff,mem_compl_iff,Z,mem_setOf_eq] using hw.2 B hB
    simpa only [mem_compl_iff,not_not] using not_congr e
  · let B := Option.some ⁻¹' C
    have hB : MeasurableSet B := excursionSomeMeasurableEmbeddingV9.measurable hC
    have ec : C = Option.some '' B := repr C h
    refine ⟨Z t I ∩ race B,(mz _ _ hI).inter (mr _ hB),?_⟩
    filter_upwards [hw] with w hw
    apply propext
    change (_ ∧ J w ∈ C) ↔ (_ ∧ N w ∈ race B)
    refine and_congr (hw.1 t) ?_
    rw [ec]
    simpa only [race,mem_iUnion,mem_inter_iff,mem_compl_iff,Z,mem_setOf_eq] using hw.2 B hB
