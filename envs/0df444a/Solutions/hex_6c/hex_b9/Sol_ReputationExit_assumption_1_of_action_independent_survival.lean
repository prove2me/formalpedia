-- Prove2me | solution 1 for ReputationExit.assumption_1_of_action_independent_survival
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:14.838263+00:00
-- url     : https://prove2.me/submissions/0a423bb6-b979-411c-8712-cb23d528dd84

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false



namespace ReputationExit.A1FAux

theorem a1_main {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    (G : StageGame n A Y)
    (hf : ∀ a, ∀ c ∈ G.C, ∀ d ∈ G.C, G.f a c = G.f a d)
    (hpos : ∀ a, ∀ c ∈ G.C, 0 < G.f a c)
    (hv : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0}) :
    G.Assumption1 := by
  intro a m _
  refine ⟨?_, hv a⟩
  rw [← hv a]
  ext c
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun d hd => ?_⟩
    have h1 := h d hd
    rw [hf a d hd c hc] at h1
    have := hpos a c hc
    nlinarith
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun d hd => ?_⟩
    rw [hf a d hd c hc]
    have := hpos a c hc
    have := h d hd
    nlinarith

end ReputationExit.A1FAux


open Set ReputationExit in
theorem solution {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    (G : StageGame n A Y)
    (hf : ∀ a, ∀ c ∈ G.C, ∀ d ∈ G.C, G.f a c = G.f a d)
    (hpos : ∀ a, ∀ c ∈ G.C, 0 < G.f a c)
    (hv : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0}) :
    G.Assumption1 :=
  ReputationExit.A1FAux.a1_main G hf hpos hv
