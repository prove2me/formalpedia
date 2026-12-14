-- Prove2me | solution 1 for AirrOpenTuzaFrontier.tuza_K4_no_cover_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:20:08.697813+00:00
-- url     : https://prove2.me/submissions/daf14f4a-b5ed-4c61-a513-a477bc51f107

import Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier

open AirrOpenTuzaFrontier

theorem solution :
    ∀ C : List (Edge 4), isCover (completeGraph 4) C → 2 ≤ C.length := by
  intro C ⟨_, hcov⟩
  cases C with
  | nil =>
    let t : Triangle 4 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩
    have ht : isTriangle (completeGraph 4) t := by simp [isTriangle, completeGraph, t]
    rcases hcov t ht with ⟨e, _, hmem⟩
    cases hmem
  | cons e rest =>
    cases rest with
    | nil =>
      rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
      dsimp only at huv
      by_cases h0 : u = 0
      · subst h0
        let t : Triangle 4 := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide⟩
        have ht : isTriangle (completeGraph 4) t := by simp [isTriangle, completeGraph, t]
        rcases hcov t ht with ⟨e', he', hmem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Edge.mk.injEq, Fin.mk.injEq, t] at he'
        omega
      · by_cases hv3 : v = 3
        · subst hv3
          let t : Triangle 4 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩
          have ht : isTriangle (completeGraph 4) t := by simp [isTriangle, completeGraph, t]
          rcases hcov t ht with ⟨e', he', hmem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Edge.mk.injEq, Fin.mk.injEq, t] at he'
          omega
        · have hu1 : u = 1 := by omega
          have hv2 : v = 2 := by omega
          subst hu1; subst hv2
          let t2 : Triangle 4 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, by decide, by decide⟩
          have ht2 : isTriangle (completeGraph 4) t2 := by simp [isTriangle, completeGraph, t2]
          rcases hcov t2 ht2 with ⟨e', he', hmem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Edge.mk.injEq, Fin.mk.injEq, t2] at he'
          omega
    | cons _ _ =>
      simp
