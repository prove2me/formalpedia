-- Prove2me | solution 1 for AirrOpenFranklFrontier.frankl_size_le_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:22:43.658074+00:00
-- url     : https://prove2.me/submissions/71f83fb5-09c0-4c01-ad53-1f092eb73a70

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier

open AirrOpenFranklFrontier

theorem solution {n : Nat} (F : UCFamily n) (hlen : F.sets.length ≤ 2) :
    ∃ i : Fin n, F.sets.length ≤ 2 * freq F i := by
  rcases F.has_nonempty with ⟨A, hA_mem, i, hAi⟩
  refine ⟨i, ?_⟩
  have hpos : 1 ≤ freq F i := by
    have hmem : A ∈ F.sets.filter (fun X => X i) := List.mem_filter.mpr ⟨hA_mem, hAi⟩
    have hne : (F.sets.filter (fun X => X i)) ≠ [] := by
      intro hnil; rw [hnil] at hmem; cases hmem
    cases hf : (F.sets.filter (fun X => X i)) with
    | nil => exact absurd hf hne
    | cons _ _ => simp [freq, hf]
  omega
