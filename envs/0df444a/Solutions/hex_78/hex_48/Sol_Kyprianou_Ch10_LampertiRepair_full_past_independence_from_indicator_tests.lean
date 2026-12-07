-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.full_past_independence_from_indicator_tests
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:23:08.041985+00:00
-- url     : https://prove2.me/submissions/2c6bc99a-3d43-471f-b79f-29bb32b69729

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

theorem solution {D S V : Type*} [MeasurableSpace D] [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure D) [IsProbabilityMeasure P] (R : Measure V) [SFinite R]
    (past : D → S) (future : D → V) (hp : Measurable past) (hf : Measurable future)
    (hTest : ∀ A : Set D, (A = univ ∨ ∃ B, MeasurableSet B ∧ A = past ⁻¹' B) →
      P.map (fun w => (A.indicator (fun _ : D => (1 : ℝ)) w,future w)) =
        (P.map (A.indicator (fun _ : D => (1 : ℝ)))).prod R) :
    IndepFun past future P ∧ P.map future = R := by
  have E (A : Set D) (hA : MeasurableSet A)
      (hTestA : A = univ ∨ ∃ B, MeasurableSet B ∧ A = past ⁻¹' B)
      (C : Set V) (hC : MeasurableSet C) :
      P (A ∩ future ⁻¹' C) = P A * R C := by
    let i := A.indicator (fun _ : D => (1 : ℝ))
    have hi : Measurable i := measurable_const.indicator hA
    have H := congrArg (fun m : Measure (ℝ × V) => m ({1} ×ˢ C)) (hTest A hTestA)
    have h1 : i ⁻¹' ({1} : Set ℝ) = A := by
      ext w
      by_cases hw : w ∈ A <;> simp [i,hw]
    rw [Measure.map_apply (hi.prodMk hf) ((measurableSet_singleton (1 : ℝ)).prod hC),
      Measure.prod_prod,Measure.map_apply hi (measurableSet_singleton (1 : ℝ)),h1] at H
    rw [show (fun w => (i w,future w)) ⁻¹' ({1} ×ˢ C) = A ∩ future ⁻¹' C from by
      ext w; change (i w ∈ ({1} : Set ℝ) ∧ future w ∈ C) ↔ _
      change w ∈ i ⁻¹' ({1} : Set ℝ) ∧ future w ∈ C ↔ _
      rw [h1]; rfl] at H
    exact H
  have hR : P.map future = R := by
    ext C hC
    rw [Measure.map_apply hf hC]
    simpa using E univ MeasurableSet.univ (Or.inl rfl) C hC
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_,hR⟩
  intro B C hB hC
  have h := E (past ⁻¹' B) (hp hB) (Or.inr ⟨B,hB,rfl⟩) C hC
  rwa [← hR,Measure.map_apply hf hC] at h

