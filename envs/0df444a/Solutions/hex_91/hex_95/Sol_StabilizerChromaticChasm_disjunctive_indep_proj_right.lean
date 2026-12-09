-- Prove2me | solution 1 for StabilizerChromaticChasm.disjunctive_indep_proj_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:47:25.084864+00:00
-- url     : https://prove2.me/submissions/fc248472-2bbe-4f29-a4d9-eee47204e972

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution {α β : Type}
    {EG : α → α → Prop} {EH : β → β → Prop} {I : List (α × β)}
    (hI : IsIndep (DisjAdj EG EH) I) :
    IsIndep EH (I.map Prod.snd) := by
  intro b hb b' hb' hEdge
  rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
  rcases List.mem_map.mp hb' with ⟨q, hq, rfl⟩
  exact hI p hp q hq (Or.inr hEdge)
