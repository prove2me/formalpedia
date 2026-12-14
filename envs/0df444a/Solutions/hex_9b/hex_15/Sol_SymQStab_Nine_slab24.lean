-- Prove2me | solution 1 for SymQStab.Nine.slab24
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:41.238261+00:00
-- url     : https://prove2.me/submissions/7b659836-4c66-4506-9096-88980ffd9139
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_42.hex_70.Thm_SymQStab_Nine_slab24SmallW1
import Theorems.hex_c4.hex_20.Thm_SymQStab_Nine_slab24LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (669 / 1000) (169 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab24SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab24LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
