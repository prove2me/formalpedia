-- Prove2me | solution 1 for SymQStab.Nine.slab32
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:59.058766+00:00
-- url     : https://prove2.me/submissions/682853b5-564b-4ddb-9e74-019c3213e158
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_21.hex_cc.Thm_SymQStab_Nine_slab32SmallW1
import Theorems.hex_f1.hex_c6.Thm_SymQStab_Nine_slab32LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (389 / 500) (4 / 5) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab32SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab32LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
