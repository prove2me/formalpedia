-- Prove2me | solution 1 for Formalism.L2.SG.Count.level_subgroup_le_compact
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:49.375555+00:00
-- url     : https://prove2.me/submissions/d3b82913-57fd-41e9-9633-a6c69edc7cb4

import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

open Formalism.L2.SG.Count

theorem solution {D : Formalism.BasicNotions.D7}
    (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
    (hG : X.LevelSubgroupCharacter) :
    ((levelSubgroupOfCharacter X hG : Subgroup X.B.I.Gf) : Set X.B.I.Gf) ⊆
      X.B.I.Kset := by
  intro x hx
  exact hx.1
