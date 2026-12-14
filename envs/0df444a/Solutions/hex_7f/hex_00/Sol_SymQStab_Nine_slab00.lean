-- Prove2me | solution 1 for SymQStab.Nine.slab00
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:15:40.491618+00:00
-- url     : https://prove2.me/submissions/d1731687-cea0-4245-9587-6372fbb1c2e4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_1a.hex_21.Thm_SymQStab_Nine_slab00SmallW1
import Theorems.hex_e6.hex_4f.Thm_SymQStab_Nine_slab00LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (3 / 20) (1 / 4) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab00SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab00LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
