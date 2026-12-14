-- Prove2me | solution 1 for AirrOpenFranklFrontier.frankl_n1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:23:00.297141+00:00
-- url     : https://prove2.me/submissions/49b9ebe5-986c-49e8-9183-4ec85c817907

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier
import Theorems.hex_8e.hex_be.Thm_AirrOpenFranklFrontier_frankl_singleton_case

open AirrOpenFranklFrontier

theorem solution (F : UCFamily 1) :
    ∃ i : Fin 1, F.sets.length ≤ 2 * freq F i := by
  rcases F.has_nonempty with ⟨A, hA_mem, i, hAi⟩
  have hsing : isSingleton i A := by
    refine ⟨hAi, fun j hj => ?_⟩
    exfalso
    exact hj (Fin.ext (by omega))
  exact ⟨i, frankl_singleton_case F i ⟨A, hA_mem, hsing⟩⟩
