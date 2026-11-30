-- Prove2me | solution 1 for MetricTSPSublinear.cut_separation_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:30:51.238048+00:00
-- url     : https://prove2.me/submissions/783daee9-17f6-424b-9a54-aa43fad95b71

import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (S : Finset (Fin n)) (s₀ : Fin n) (hs₀ : s₀ ∈ S)
    (x : Sym2 (Fin n) → ℝ) :
    IsCutFeasible S x ↔
      (∀ e, 0 ≤ x e) ∧ ∀ t ∈ S, t ≠ s₀ → ∀ A ⊆ S, s₀ ∈ A → t ∉ A →
        1 ≤ ∑ e ∈ cutEdges S A, x e := by
  have hcomp : ∀ A ⊆ S, cutEdges S (S \ A) = cutEdges S A := by
    intro A hA
    unfold cutEdges
    rw [Finset.sdiff_sdiff_eq_self hA]
    ext e
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨b, a, ⟨hb, ha⟩, Sym2.eq_swap⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨b, a, ⟨hb, ha⟩, Sym2.eq_swap⟩
  constructor
  · rintro ⟨hx, hcut⟩
    refine ⟨hx, fun t ht hts A hA hsA htA => hcut A hA ⟨s₀, hsA⟩ ?_⟩
    rintro rfl; exact htA ht
  · rintro ⟨hx, hcut⟩
    refine ⟨hx, fun A hA hne hAS => ?_⟩
    by_cases hsA : s₀ ∈ A
    · obtain ⟨t, htS, htA⟩ : ∃ t ∈ S, t ∉ A := by
        by_contra h; push Not at h
        exact hAS (Finset.Subset.antisymm hA h)
      exact hcut t htS (by rintro rfl; exact htA hsA) A hA hsA htA
    · obtain ⟨t, htA⟩ := hne
      rw [← hcomp A hA]
      refine hcut t (hA htA) (by rintro rfl; exact hsA htA) (S \ A) Finset.sdiff_subset ?_ ?_
      · exact Finset.mem_sdiff.mpr ⟨hs₀, hsA⟩
      · intro h; exact (Finset.mem_sdiff.mp h).2 htA
