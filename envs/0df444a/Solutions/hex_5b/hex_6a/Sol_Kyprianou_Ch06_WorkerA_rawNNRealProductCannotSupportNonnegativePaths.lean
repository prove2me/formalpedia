-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.rawNNRealProductCannotSupportNonnegativePaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:35:51.906141+00:00
-- url     : https://prove2.me/submissions/c797e93b-9d73-49d8-bae2-309dbe0790fd

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Countable.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Defs
open scoped NNReal
open MeasureTheory Set

/-- Countable-coordinate support sigma algebra on an arbitrary raw product. -/
@[instance_reducible] def countableCoordinateSpace (I : Type) : MeasurableSpace (I → ℝ) where
  MeasurableSet' A := ∃ S : Set I, S.Countable ∧
    ∀ x y : I → ℝ, (∀ i ∈ S, x i = y i) → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨∅, Set.countable_empty, by simp⟩
  measurableSet_compl A h := by
    obtain ⟨S, hS, h⟩ := h
    exact ⟨S, hS, fun x y hxy => by simpa only [Set.mem_compl_iff] using not_congr (h x y hxy)⟩
  measurableSet_iUnion A h := by
    classical
    choose S hS hdep using h
    refine ⟨⋃ n, S n, Set.countable_iUnion hS, ?_⟩
    intro x y hxy
    simp only [Set.mem_iUnion]
    exact exists_congr fun n => hdep n x y
      (fun i hi => hxy i (Set.mem_iUnion.mpr ⟨n, hi⟩))

/-- Product-measurable events depend on only countably many coordinates. -/
theorem measurableSet_countableCoordinates (I : Type)
    (A : Set (I → ℝ)) (hA : MeasurableSet A) :
    ∃ S : Set I, S.Countable ∧
      ∀ x y : I → ℝ, (∀ i ∈ S, x i = y i) → (x ∈ A ↔ y ∈ A) := by
  have hle : (MeasurableSpace.pi : MeasurableSpace (I → ℝ)) ≤ countableCoordinateSpace I := by
    unfold MeasurableSpace.pi
    apply iSup_le
    intro i
    rw [MeasurableSpace.le_def]
    intro B hB
    obtain ⟨T, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    refine ⟨{i}, Set.countable_singleton i, ?_⟩
    intro x y hxy
    change x i ∈ T ↔ y i ∈ T
    rw [hxy i (Set.mem_singleton i)]
  exact MeasurableSpace.le_def.mp hle A hA

/-- No probability measure on the raw product has a.e. everywhere nonnegative paths. -/
theorem rawProductNotAENonnegative (I : Type) [Uncountable I]
    (P : Measure (I → ℝ)) [IsProbabilityMeasure P] :
    ¬ (∀ᵐ omega ∂P, ∀ t : I, 0 ≤ omega t) := by
  classical
  intro h
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨S,hS,hdep⟩ := measurableSet_countableCoordinates I N hm
  have hSuniv : S ≠ Set.univ := fun he => Set.not_countable_univ (he ▸ hS)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra! ha
    exact hSuniv (Set.eq_univ_of_forall ha)
  have hn : N = Set.univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    let y : I → ℝ := Function.update x t (-1)
    have hy : y ∈ {omega : I → ℝ | ¬ ∀ t : I, 0 ≤ omega t} := by
      intro hall
      have := hall t
      simp [y] at this
      exact (not_le_of_gt zero_lt_one) this
    have hxy : ∀ i ∈ S, x i = y i := by
      intro i hi
      have hn : i ≠ t := fun he => ht (he ▸ hi)
      exact (Function.update_of_ne hn (-1) x).symm
    exact (hdep x y hxy).mpr (hN hy)
  rw [hn, measure_univ] at hz
  exact one_ne_zero hz

/-- Exact obstruction to the positive witness in Chapter 6 M7. -/
theorem solution
    (P : Measure (NNReal → ℝ)) [IsProbabilityMeasure P] :
    ¬ (∀ᵐ omega ∂P, ∀ t : NNReal, 0 ≤ omega t) := by
  let f : ℝ → NNReal := fun x => ⟨Real.exp x, (Real.exp_pos x).le⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Real.exp_injective (congrArg Subtype.val h)
  letI : Uncountable NNReal := hf.uncountable
  exact rawProductNotAENonnegative NNReal P
