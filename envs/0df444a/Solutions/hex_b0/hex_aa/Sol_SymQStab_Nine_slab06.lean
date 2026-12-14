-- Prove2me | solution 1 for SymQStab.Nine.slab06
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:17.544065+00:00
-- url     : https://prove2.me/submissions/8f516c76-c3ad-4565-badb-91a8abd22484
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_93.hex_aa.Thm_SymQStab_Nine_slab06SmallW1
import Theorems.hex_6e.hex_28.Thm_SymQStab_Nine_slab06LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (257 / 500) (53 / 100) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab06SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab06LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
