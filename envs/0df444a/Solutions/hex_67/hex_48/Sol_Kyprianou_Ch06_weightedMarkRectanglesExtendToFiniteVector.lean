-- Prove2me | solution 1 for Kyprianou.Ch06.weightedMarkRectanglesExtendToFiniteVector
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T14:31:20.234424+00:00
-- url     : https://prove2.me/submissions/c38f216d-bf7f-4d8e-a73c-b88ac93e3260

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] (k : Nat)
    (Y Z : Omega → Fin k → E) (hY : Measurable Y) (hZ : Measurable Z)
    (A B : Set Omega) (_hA : MeasurableSet A) (_hB : MeasurableSet B)
    (hrect : ∀ C : Fin k → Set E, (∀ i, MeasurableSet (C i)) →
      P (A ∩ {w | ∀ i, Y w i ∈ C i}) =
      P (B ∩ {w | ∀ i, Z w i ∈ C i})) :
    ∀ C : Set (Fin k → E), MeasurableSet C →
      P (A ∩ Y ⁻¹' C) = P (B ∩ Z ⁻¹' C) := by
  intro C hC
  set μ : Measure (Fin k → E) := (P.restrict A).map Y with hμ
  set ν : Measure (Fin k → E) := (P.restrict B).map Z with hν
  have hμν : μ = ν := by
    refine Measure.ext_of_generateFrom_of_iUnion
      (pi univ '' pi univ fun i => {s : Set E | MeasurableSet s})
      (fun _ => Set.univ) ?_ ?_ ?_ ?_ ?_ ?_
    · exact generateFrom_pi.symm
    · exact isPiSystem_pi
    · rw [Set.iUnion_const]
    · intro i
      exact ⟨fun _ => univ, fun i _ => MeasurableSet.univ, by simp⟩
    · intro i
      simp only [hμ]
      rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ne_top _ _
    · rintro s ⟨D, hD, rfl⟩
      have hmD : MeasurableSet (Set.pi univ D) :=
        MeasurableSet.pi Set.countable_univ (fun i _ => hD i (Set.mem_univ i))
      rw [hμ, hν, Measure.map_apply hY hmD, Measure.map_apply hZ hmD,
        Measure.restrict_apply (hY hmD), Measure.restrict_apply (hZ hmD)]
      have hYp : Y ⁻¹' (Set.pi univ D) = {w | ∀ i, Y w i ∈ D i} := by
        ext w; simp [Set.mem_pi]
      have hZp : Z ⁻¹' (Set.pi univ D) = {w | ∀ i, Z w i ∈ D i} := by
        ext w; simp [Set.mem_pi]
      rw [hYp, hZp, Set.inter_comm {w : Omega | ∀ i, Y w i ∈ D i} A,
        Set.inter_comm {w : Omega | ∀ i, Z w i ∈ D i} B]
      exact hrect D (fun i => hD i (Set.mem_univ i))
  have hCμ : μ C = P (A ∩ Y ⁻¹' C) := by
    rw [hμ, Measure.map_apply hY hC, Measure.restrict_apply (hY hC), Set.inter_comm]
  have hCν : ν C = P (B ∩ Z ⁻¹' C) := by
    rw [hν, Measure.map_apply hZ hC, Measure.restrict_apply (hZ hC), Set.inter_comm]
  rw [← hCμ, ← hCν, hμν]
