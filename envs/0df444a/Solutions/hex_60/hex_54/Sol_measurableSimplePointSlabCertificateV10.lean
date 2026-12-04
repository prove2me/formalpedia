-- Prove2me | solution 1 for measurableSimplePointSlabCertificateV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:45:50.128254+00:00
-- url     : https://prove2.me/submissions/7f833f28-888d-4820-835f-e6d63409afc8

import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem allSeparatingCountsZeroOneDiracV10
    {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (A : ℕ → Set E) (hAm : ∀ n, MeasurableSet (A n))
    (hAsep : ∀ x ∈ (univ : Set E), ∀ y ∈ (univ : Set E),
      (∀ n, x ∈ A n ↔ y ∈ A n) → x = y)
    (h01 : ∀ n, μ (A n) = 0 ∨ μ (A n) = 1) : ∃ x, μ = Measure.dirac x := by
  classical
  let B := fun n => if h : μ (A n) = 1 then A n else (A n)ᶜ
  have mBn : MeasurableSet (⋂ n, B n) := by
    refine MeasurableSet.iInter fun n ↦ ?_
    simp only [dite_eq_ite, B]
    split_ifs
    · exact hAm n
    · exact (hAm n).compl
  have hBn : μ (⋂ n, B n) = 1 := by
    refine (prob_compl_eq_zero_iff mBn).mp ?_
    simp only [dite_eq_ite, compl_iInter, measure_iUnion_null_iff, B]
    intro n
    split_ifs with h
    · simp_all
    · rw [compl_compl]
      rcases h01 n with (h₀ | h₁)
      · exact h₀
      · simp_all
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ⋂ n, B n = {x₀} := by
    simp_rw [eq_singleton_iff_unique_mem]
    have neBn : (⋂ n, B n).Nonempty := by
      by_contra! h
      rw [h] at hBn
      simp_all
    refine ⟨neBn.some, neBn.some_mem, fun y hy ↦ ?_⟩
    refine hAsep y (by trivial) neBn.some (by trivial) fun n ↦ ?_
    have hsome := neBn.some_mem
    simp only [dite_eq_ite, mem_iInter, B] at hsome hy
    specialize hsome n
    specialize hy n
    constructor
    · intro h
      split_ifs at hy with hμAn
      · simpa [hμAn] using! hsome
      · contradiction
    · intro h
      split_ifs at hsome with hμAn
      · simpa [hμAn] using! hy
      · contradiction
  use x₀
  ext s hs
  by_cases h : x₀ ∈ s
  · simp [h]
    have : μ {x₀} ≤ μ s := measure_mono (μ := μ) (by grind)
    rw [← hx₀, hBn] at this
    simp_all
  · simp [h]
    have : μ s ≤ μ {x₀}ᶜ := measure_mono (μ := μ) (by grind)
    rw [← hx₀, measure_compl mBn (by simp), MeasureTheory.measure_univ, hBn] at this
    simp_all

private theorem measurableZeroOrSingleAtomRestrictionV10
    {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (U : Set E) (hU : MeasurableSet U) :
    MeasurableSet {μ : Measure E | μ.restrict U = 0 ∨ ∃ a : E, μ.restrict U = Measure.dirac a} := by
  classical
  letI : MeasurableSingletonClass E := MeasurableSpace.measurableSingletonClass_of_countablySeparated
  obtain ⟨A,hAm,hAsep⟩ := exists_seq_separating (α := E) MeasurableSet.univ univ
  let ev (S : Set E) (μ : Measure E) := (μ.restrict U) S
  have mev (S : Set E) (hS : MeasurableSet S) : Measurable (ev S) := by
    simpa [ev,Measure.restrict_apply hS] using Measure.measurable_coe (hS.inter hU)
  have he : {μ : Measure E | μ.restrict U = 0 ∨ ∃ a : E, μ.restrict U = Measure.dirac a} =
      {μ | ev univ μ = 0} ∪ ({μ | ev univ μ = 1} ∩ ⋂ n, {μ | ev (A n) μ = 0 ∨ ev (A n) μ = 1}) := by
    ext μ
    simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_iInter]
    constructor
    · rintro (h | ⟨a,h⟩)
      · exact Or.inl (by change (μ.restrict U) univ = 0; rw [h]; rfl)
      · refine Or.inr ⟨by change (μ.restrict U) univ = 1; rw [h]; simp,fun n => ?_⟩
        dsimp [ev]; rw [h,Measure.dirac_apply' _ (hAm n)]
        by_cases ha : a ∈ A n <;> simp [ha]
    · rintro (h | ⟨h,q⟩)
      · exact Or.inl (Measure.measure_univ_eq_zero.mp h)
      · letI : IsProbabilityMeasure (μ.restrict U) := ⟨h⟩
        exact Or.inr (allSeparatingCountsZeroOneDiracV10 (μ.restrict U) A hAm hAsep q)
  rw [he]
  exact (measurableSet_eq_fun (mev _ MeasurableSet.univ) measurable_const).union
    ((measurableSet_eq_fun (mev _ MeasurableSet.univ) measurable_const).inter (MeasurableSet.iInter fun n =>
      (measurableSet_eq_fun (mev _ (hAm n)) measurable_const).union (measurableSet_eq_fun (mev _ (hAm n)) measurable_const)))

theorem solution
    {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (t : E → NNReal) (ht : Measurable t)
    (C : ℕ → ℕ → ℕ → Set E) (hm : ∀ k n i, MeasurableSet (C k n i)) :
    MeasurableSet {μ : Measure E | μ (t ⁻¹' {0}) = 0 ∧ ∀ k, ∃ n, ∀ i,
      μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} := by
  have he : {μ : Measure E | μ (t ⁻¹' {0}) = 0 ∧ ∀ k, ∃ n, ∀ i,
      μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} =
      {μ : Measure E | μ (t ⁻¹' {0}) = 0} ∩ ⋂ k, ⋃ n, ⋂ i,
        {μ : Measure E | μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
  rw [he]
  exact (measurableSet_eq_fun (Measure.measurable_coe (ht (measurableSet_singleton 0))) measurable_const).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
      measurableZeroOrSingleAtomRestrictionV10 (C k n i) (hm k n i))
