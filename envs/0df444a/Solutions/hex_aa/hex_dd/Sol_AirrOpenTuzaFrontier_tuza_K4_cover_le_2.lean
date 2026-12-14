-- Prove2me | solution 1 for AirrOpenTuzaFrontier.tuza_K4_cover_le_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:19:52.178222+00:00
-- url     : https://prove2.me/submissions/640b538b-6e16-436c-a0b4-952a92cdd727

import Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier

open AirrOpenTuzaFrontier

theorem solution :
    ∃ C : List (Edge 4), isCover (completeGraph 4) C ∧ C.length ≤ 2 := by
  let e1 : Edge 4 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
  let e2 : Edge 4 := ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide⟩
  refine ⟨[e1, e2], ⟨?_, ?_⟩, by decide⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [isEdge, completeGraph, e1, e2]
  · intro t _
    rcases t with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hab, hbc⟩
    dsimp only at hab hbc
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h1 : a = 0 ∧ b = 1
    · rcases h1 with ⟨rfl, rfl⟩
      exact ⟨e1, Or.inl rfl, Or.inl rfl⟩
    · have h2 : b = 2 ∧ c = 3 := by omega
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨e2, Or.inr (Or.inl rfl), Or.inr rfl⟩
