-- Prove2me | solution 1 for AutobidInapprox.sound_round_clauses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:52.173513+00:00
-- url     : https://prove2.me/submissions/98154f36-6dd7-4e68-9891-43ed27bbb371

import Mathlib

noncomputable section
open Classical

theorem solution {V L ι : Type} [Fintype ι] [Nonempty L] (cl : ι → Finset (V × L))
    (m : V → L → ℝ) (ε : ℝ) (hε : ε < 1)
    (hsound : ∀ i σ σ', σ ≠ σ' → min (m i σ) (m i σ') ≤ 1 + ε) :
    ∃ z : V → L, (Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m p.1 p.2)).card ≤
      (Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card := by
  classical
  -- the activated label of each variable, if any
  let z : V → L := fun i => if h : ∃ σ, 2 ≤ m i σ then h.choose else Classical.arbitrary L
  have hz : ∀ i σ, 2 ≤ m i σ → z i = σ := by
    intro i σ hσ
    have h : ∃ σ, 2 ≤ m i σ := ⟨σ, hσ⟩
    simp only [z, dif_pos h]
    by_contra hne
    have := hsound i _ _ hne
    have h1 := h.choose_spec
    have : min (m i h.choose) (m i σ) ≥ 2 := le_min h1 hσ
    linarith
  refine ⟨z, Finset.card_le_card (fun c hc => ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨p, hp, h2⟩ := hc
  exact ⟨p, hp, hz p.1 p.2 h2⟩
