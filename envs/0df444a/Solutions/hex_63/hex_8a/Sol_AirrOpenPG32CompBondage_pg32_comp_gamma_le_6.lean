-- Prove2me | solution 1 for AirrOpenPG32CompBondage.pg32_comp_gamma_le_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:17:44.533842+00:00
-- url     : https://prove2.me/submissions/f41e811f-e49c-471f-8191-7c4c00bb57c6

import Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage

open AirrOpenPG32CompBondage

theorem solution :
    ∃ A B : List (Fin 15), A.length + B.length = 6 ∧ dominatesAfterDel [] A B = true := by
  refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩],
          [⟨7, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], ?_, ?_⟩
  · decide
  · decide
