-- Prove2me | solution 1 for Mata2024.Bridges.segmentedMeasureSingularity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:27:19.870801+00:00
-- url     : https://prove2.me/submissions/9d454f18-035c-49e5-9a49-22faf6061fdd

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (I : ℕ → Set Ω)
    (hI : ∀ n, MeasurableSet (I n))
    (hD : ∀ n m, n ≠ m → Disjoint (I n) (I m))
    (μ ν : ℕ → Measure Ω)
    (hμ : ∀ n, μ n (I n)ᶜ = 0) (hν : ∀ n, ν n (I n)ᶜ = 0)
    (hS : ∀ n, μ n ⟂ₘ ν n) :
    Measure.sum μ ⟂ₘ Measure.sum ν := by
  choose A hAm hA0 hA1 using hS
  refine ⟨⋃ n, A n ∩ I n, MeasurableSet.iUnion fun n => (hAm n).inter (hI n), ?_, ?_⟩
  · rw [Measure.sum_apply_of_countable]
    refine ENNReal.tsum_eq_zero.mpr fun m => ?_
    apply measure_mono_null (t := A m ∪ (I m)ᶜ)
    · intro x hx
      by_contra hc
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
      obtain ⟨hxA, hxI⟩ := hc
      simp only [mem_iUnion] at hx
      obtain ⟨k, hkA, hkI⟩ := hx
      by_cases hk : k = m
      · subst hk; exact hxA hkA
      · exact (hD k m hk).le_bot ⟨hkI, hxI⟩
    · exact measure_union_null (hA0 m) (hμ m)
  · rw [Measure.sum_apply_of_countable]
    refine ENNReal.tsum_eq_zero.mpr fun m => ?_
    apply measure_mono_null (t := (A m)ᶜ ∪ (I m)ᶜ)
    · intro x hx
      by_contra hc
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
      obtain ⟨hxA, hxI⟩ := hc
      exact hx (mem_iUnion.mpr ⟨m, hxA, hxI⟩)
    · exact measure_union_null (hA1 m) (hν m)
