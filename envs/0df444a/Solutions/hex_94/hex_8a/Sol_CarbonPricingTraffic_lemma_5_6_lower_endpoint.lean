-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_lower_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:14.71252+00:00
-- url     : https://prove2.me/submissions/e1ec9536-fe9c-4e59-988a-39f86844b035

import Mathlib

theorem solution {X : Type} (WE : ℝ → Set X) (G : X → ℝ) (B llo : ℝ)
    (hne : ∀ l, 0 ≤ l → (WE l).Nonempty)
    (hclosed : IsClosed {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x})
    (hlo : ∀ l, 0 ≤ l → ∀ x ∈ WE l, G x ≤ B → llo ≤ l) (hpos : 0 < llo) :
    Set.Ioo 0 llo ⊆ {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∧
    ∃ z ∈ WE llo, B ≤ G z := by
  have hsub : Set.Ioo 0 llo ⊆ {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} := by
    rintro l ⟨hl0, hl1⟩
    obtain ⟨x, hx⟩ := hne l hl0.le
    refine ⟨hl0.le, x, hx, ?_⟩
    by_contra h
    push Not at h
    have := hlo l hl0.le x hx h.le
    linarith
  refine ⟨hsub, ?_⟩
  have hcl : closure (Set.Ioo 0 llo) ⊆ {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} :=
    closure_minimal hsub hclosed
  rw [closure_Ioo hpos.ne] at hcl
  obtain ⟨-, z, hz, hzB⟩ := hcl ⟨hpos.le, le_rfl⟩
  exact ⟨z, hz, hzB⟩
