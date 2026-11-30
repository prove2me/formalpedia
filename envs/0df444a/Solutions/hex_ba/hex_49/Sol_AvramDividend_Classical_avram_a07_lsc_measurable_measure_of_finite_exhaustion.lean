-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_measurable_measure_of_finite_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:24:40.466966+00:00
-- url     : https://prove2.me/submissions/7e3d6bc4-e55c-4da8-a9d9-e11310ddd1f7

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem solution
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (M : Ω → Measure E) (S : Set (Set E))
    (hgen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom S)
    (hpi : IsPiSystem S) (C : ℕ → Set E)
    (hC : ∀ n, MeasurableSet (C n)) (hmono : Monotone C)
    (hcover : (⋃ n, C n) = univ)
    (hfinite : ∀ n ω, M ω (C n) < ⊤)
    (hbasic : ∀ n A, A ∈ S → Measurable (fun ω => M ω (A ∩ C n)))
    (htotal : ∀ n, Measurable (fun ω => M ω (C n))) :
    Measurable M := by
  have hRestr (n : ℕ) : Measurable (fun ω => (M ω).restrict (C n)) := by
    let (ω : Ω) : IsFiniteMeasure ((M ω).restrict (C n)) :=
      ⟨by simpa using hfinite n ω⟩
    apply Measurable.measure_of_isPiSystem hgen hpi
    · intro A hA
      have hAm : MeasurableSet A := by
        change @MeasurableSet E (inferInstance : MeasurableSpace E) A
        rw [hgen]
        exact MeasurableSpace.measurableSet_generateFrom hA
      simpa only [Measure.restrict_apply hAm] using hbasic n A hA
    · simpa using htotal n
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hset : (⋃ n, A ∩ C n) = A := by rw [← inter_iUnion,hcover,inter_univ]
  have hMon : Monotone (fun n => A ∩ C n) :=
    fun i j hij => inter_subset_inter_right _ (hmono hij)
  have heq : (fun ω => M ω A) = fun ω => ⨆ n, (M ω).restrict (C n) A := by
    funext ω
    simp only [Measure.restrict_apply hA]
    rw [← hMon.measure_iUnion,hset]
  rw [heq]
  exact Measurable.iSup fun n => (Measure.measurable_coe hA).comp (hRestr n)
