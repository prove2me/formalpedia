-- Prove2me | solution 1 for SymQStab.Half.regime1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:22:39.046669+00:00
-- url     : https://prove2.me/submissions/4e01fe6b-b11e-4b3a-b802-671e23eeca42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_fa.hex_a1.Thm_SymQStab_Half_regime1SmallW1
import Theorems.hex_ff.hex_4f.Thm_SymQStab_Half_regime1LargeW1

open SymQStab.Spec (IsBalanced IsBounded deficit)
open SymQStab.Structure (W1 HalfOrderQuarter)

theorem solution :
    HalfOrderQuarter := by
  intro N f ρ hbal hbdd hρ
  by_cases hW1 : W1 f ≤ 1 / 2
  · exact SymQStab.Half.regime1SmallW1 N f ρ hbal hbdd hW1 hρ
  · push_neg at hW1
    exact SymQStab.Half.regime1LargeW1 N f ρ hbal hbdd hW1 hρ
