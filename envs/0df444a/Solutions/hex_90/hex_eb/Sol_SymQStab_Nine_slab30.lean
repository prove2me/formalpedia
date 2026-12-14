-- Prove2me | solution 1 for SymQStab.Nine.slab30
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:54.376575+00:00
-- url     : https://prove2.me/submissions/35f548e9-a289-407a-819f-221f4bda5599
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_e1.hex_83.Thm_SymQStab_Nine_slab30SmallW1
import Theorems.hex_b8.hex_ff.Thm_SymQStab_Nine_slab30LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (369 / 500) (189 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab30SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab30LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
