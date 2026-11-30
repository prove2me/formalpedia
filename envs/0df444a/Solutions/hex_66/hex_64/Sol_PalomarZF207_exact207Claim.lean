-- Prove2me | solution 1 for PalomarZF207.exact207Claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-26T17:52:36.541135+00:00
-- url     : https://prove2.me/submissions/95aee6df-f3aa-4df4-af56-71b29f43c2c8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_33.hex_11.Def_palomar_zf207_statement
import Theorems.hex_93.hex_24.Thm_PalomarZF207_represents207_exists
import Theorems.hex_4d.hex_4a.Thm_PalomarZF207_neg_unprovable_of_represents207
import Theorems.hex_55.hex_99.Thm_PalomarZF207_halt_unprovable_of_sigma1_sound
import Theorems.hex_e9.hex_9a.Thm_PalomarZF207_sigma1_sound_consistent

open PalomarZF207

theorem solution : Exact207Claim := by
  obtain ⟨H, hH⟩ := represents207_exists
  exact ⟨H, hH, neg_unprovable_of_represents207 H hH, fun hs =>
    ⟨halt_unprovable_of_sigma1_sound H hH hs,
     neg_unprovable_of_represents207 H hH (sigma1_sound_consistent hs)⟩⟩
