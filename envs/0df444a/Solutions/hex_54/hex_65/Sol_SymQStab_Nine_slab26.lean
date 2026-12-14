-- Prove2me | solution 1 for SymQStab.Nine.slab26
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:45.416226+00:00
-- url     : https://prove2.me/submissions/80291ee7-8341-43e6-8665-9adbbd4315de
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_d9.hex_f1.Thm_SymQStab_Nine_slab26SmallW1
import Theorems.hex_cc.hex_ef.Thm_SymQStab_Nine_slab26LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (687 / 1000) (349 / 500) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab26SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab26LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
