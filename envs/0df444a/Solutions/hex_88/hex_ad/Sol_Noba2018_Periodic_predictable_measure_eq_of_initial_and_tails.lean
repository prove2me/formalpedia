-- Prove2me | solution 1 for Noba2018.Periodic.predictable_measure_eq_of_initial_and_tails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:36:28.902393+00:00
-- url     : https://prove2.me/submissions/372070cf-51c1-4679-bdc6-b6dd2395332f

import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false


/-- Finite measures on a predictable product agree if they have the same total
mass and the same initial and future rectangles carrying earlier information. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (μ ν : @Measure (ℝ≥0 × Ω) F.predictable)
    (hFin : μ univ ≠ ⊤) (hTotal : μ univ = ν univ)
    (hInitial : ∀ A : Set Ω, MeasurableSet[F 0] A →
      μ ({0} ×ˢ A) = ν ({0} ×ˢ A))
    (hTail : ∀ t : ℝ≥0, ∀ A : Set Ω, MeasurableSet[F t] A →
      μ (Ioi t ×ˢ A) = ν (Ioi t ×ˢ A)) : μ = ν := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let S : Set (Set (ℝ≥0 × Ω)) :=
    {s | ∃ A, MeasurableSet[F 0] A ∧ s = {0} ×ˢ A} ∪
    {s | ∃ t A, MeasurableSet[F t] A ∧ s = Ioi t ×ˢ A}
  have hPi : IsPiSystem S := by
    rintro a (⟨A,hA,rfl⟩ | ⟨s,A,hA,rfl⟩) b (⟨B,hB,rfl⟩ | ⟨t,B,hB,rfl⟩) hab
    · exact Or.inl ⟨A∩B,hA.inter hB,by rw [prod_inter_prod]; simp⟩
    · rcases hab with ⟨p,h1,h2⟩
      have hzero : p.1 = 0 := h1.1
      have ht : t < p.1 := h2.1
      rw [hzero] at ht
      exact False.elim (not_lt_of_ge zero_le ht)
    · rcases hab with ⟨p,h1,h2⟩
      have hzero : p.1 = 0 := h2.1
      have hs : s < p.1 := h1.1
      rw [hzero] at hs
      exact False.elim (not_lt_of_ge zero_le hs)
    · exact Or.inr ⟨max s t,A∩B,(F.mono (le_max_left _ _) _ hA).inter
        (F.mono (le_max_right _ _) _ hB),by rw [prod_inter_prod,Ioi_inter_Ioi]⟩
  have hAgree : ∀ s ∈ S, μ s = ν s := by
    rintro s (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact hInitial A hA
    · exact hTail t A hA
  refine Measure.ext_of_generateFrom_of_cover (S := S) (T := {univ}) ?_
    (countable_singleton _) hPi (by simp) ?_ ?_ ?_
  · rfl
  · intro t ht
    simpa [mem_singleton_iff.mp ht] using hFin
  · intro t ht s hs
    simpa [mem_singleton_iff.mp ht] using hAgree s hs
  · intro t ht
    simpa [mem_singleton_iff.mp ht] using hTotal


