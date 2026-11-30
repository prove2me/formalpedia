-- Prove2me | solution 1 for MeasureTheory.IsStoppingTime.biInf_u0027__p2m_98073f2be887
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:42.136483+00:00
-- url     : https://prove2.me/submissions/2b74a32f-32a4-4f2f-9aaa-c2aa1ec64a8d

import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic


open MeasureTheory

open Filter Topology in

theorem _root_.solution {ι Ω κ : Type*} {m : MeasurableSpace Ω}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] {f : Filtration ι m} {τ : κ → Ω → WithTop ι} {s : Set κ}
    (hs : s.Countable) [f.IsRightContinuous] (hτ : ∀ n ∈ s, IsStoppingTime f (τ n)) :
    IsStoppingTime f (fun ω ↦ ⨅ n ∈ s, τ n ω)  := by
  have hlt : ∀ i, MeasurableSet[f i] {ω | ⨅ n ∈ s, τ n ω < i} := by
    intro i
    apply MeasurableSet.of_compl
    rw [(_ : {ω | ⨅ n ∈ s, τ n ω < i}ᶜ = ⋂ n ∈ s, {ω | (i:WithTop ι) ≤ τ n ω})]
    · exact MeasurableSet.biInter hs <| fun n hn ↦ (hτ n hn).measurableSet_ge i
    · ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, le_iInf_iff, Set.mem_iInter]
  refine MeasureTheory.isStoppingTime_of_measurableSet_lt_of_isRightContinuous' (fun i => ?_) (fun i hi => ?_)
  · exact hlt i
  have hgap : ∀ x : WithTop ι, (i:WithTop ι) < x → ∀ y : κ → WithTop ι, (∀ n ∈ s, (i:WithTop ι) < y n) → (i:WithTop ι) < ⨅ n ∈ s, y n := by
    intro x _ y hy
    by_cases hmax : ∃ j, i < j
    · have hU : ∃ a, i < a ∧ Set.Ioo i a = ∅ := by
        have h1 : (∅ : Set ι) ∈ nhdsWithin i (Set.Ioi i) := by rw [hi]; trivial
        rw [mem_nhdsGT_iff_exists_Ioo_subset' hmax.choose_spec] at h1
        obtain ⟨a, ha, h2⟩ := h1
        exact ⟨a, ha, Set.subset_empty_iff.1 h2⟩
      obtain ⟨a, ha, he⟩ := hU
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ha) (le_iInf₂ fun n hn => ?_)
      have := hy n hn
      cases h : y n with
      | top => exact le_top
      | coe b =>
        rw [h, WithTop.coe_lt_coe] at this
        refine WithTop.coe_le_coe.2 (le_of_not_gt fun hb => ?_)
        have : b ∈ Set.Ioo i a := ⟨this, hb⟩
        rw [he] at this
        exact this
    · have htop : ∀ n ∈ s, y n = ⊤ := by
        intro n hn
        have := hy n hn
        cases h : y n with
        | top => rfl
        | coe b =>
          rw [h, WithTop.coe_lt_coe] at this
          exact absurd ⟨b, this⟩ hmax
      have : ⨅ n ∈ s, y n = ⊤ := by
        simp only [iInf_eq_top]; exact htop
      rw [this]; exact WithTop.coe_lt_top i
  have e : {ω | ⨅ n ∈ s, τ n ω = (i:WithTop ι)} = {ω | ⨅ n ∈ s, τ n ω < i}ᶜ ∩ ⋃ n ∈ s, {ω | τ n ω ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      refine ⟨by rw [h]; exact lt_irrefl _, ?_⟩
      by_contra hc
      push Not at hc
      have := hgap ⊤ (WithTop.coe_lt_top i) (fun n => τ n ω) hc
      rw [h] at this
      exact lt_irrefl _ this
    · rintro ⟨h1, n, hn, h2⟩
      exact le_antisymm ((iInf₂_le n hn).trans h2) (le_of_not_gt h1)
  show MeasurableSet[f i] {ω | ⨅ n ∈ s, τ n ω = (i:WithTop ι)}
  rw [e]
  exact (hlt i).compl.inter (MeasurableSet.biUnion hs fun n hn => hτ n hn i)


