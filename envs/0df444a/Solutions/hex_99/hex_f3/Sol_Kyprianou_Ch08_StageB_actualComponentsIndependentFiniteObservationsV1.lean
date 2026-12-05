-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualComponentsIndependentFiniteObservationsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:29.141451+00:00
-- url     : https://prove2.me/submissions/6b5b02e2-d395-4c95-886d-6e272483c79c

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n m : ℕ) (C : CompetingRiskPathData Ω n)
    (triples : Fin n → LevyKhintchineTriple)
    (h : HasIndependentCompetingLevyComponents P n C D triples) (ts : Fin m → ℝ≥0) :
    iIndepFun (fun (i : Fin n) (w : Ω) (j : Fin m) => C.component i (ts j) w) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I S hS
  let A : Fin n → Set (Fin m → ℝ) := fun i => if i ∈ I then S i else univ
  have hAm (i : Fin n) : MeasurableSet (A i) := by
    by_cases hi : i ∈ I
    · simpa [A,hi] using hS i hi
    · simp [A,hi]
  have hP := h.2.2 m ts A hAm
  have hL : {w | ∀ i : Fin n, (fun j => C.component i (ts j) w) ∈ A i} =
      ⋂ i ∈ I, (fun w j => C.component i (ts j) w) ⁻¹' S i := by
    ext w
    simp [A, Set.mem_iInter, Set.mem_preimage, apply_ite]
  have hR (i : Fin n) (hi : i ∉ I) :
      P {w | (fun j => C.component i (ts j) w) ∈ A i} = 1 := by simp [A,hi]
  rw [hL] at hP
  rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => hR i hi)] at hP
  rw [hP]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [A, if_pos hi, Set.preimage]
