-- Prove2me | solution 1 for SymQStab.Nine.slab08
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:19.57053+00:00
-- url     : https://prove2.me/submissions/d73a1e83-bcb3-4c38-a63c-bf03f12fd2ad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_3d.hex_13.Thm_SymQStab_Nine_slab08SmallW1
import Theorems.hex_1c.hex_5d.Thm_SymQStab_Nine_slab08LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (271 / 500) (137 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab08SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab08LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
