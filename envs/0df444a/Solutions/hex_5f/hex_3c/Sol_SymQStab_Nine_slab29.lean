-- Prove2me | solution 1 for SymQStab.Nine.slab29
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:52.103487+00:00
-- url     : https://prove2.me/submissions/14aeaeac-69bb-44d6-9b64-7a2c5ecc9422
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_08.hex_1a.Thm_SymQStab_Nine_slab29SmallW1
import Theorems.hex_4f.hex_17.Thm_SymQStab_Nine_slab29LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (723 / 1000) (369 / 500) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab29SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab29LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
