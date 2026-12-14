-- Prove2me | solution 1 for SymQStab.Nine.slab23
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:38.507762+00:00
-- url     : https://prove2.me/submissions/b92b7ab6-aeb7-4946-8aa0-a4780bcb1320
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_6b.hex_61.Thm_SymQStab_Nine_slab23SmallW1
import Theorems.hex_be.hex_83.Thm_SymQStab_Nine_slab23LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (661 / 1000) (669 / 1000) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab23SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab23LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
