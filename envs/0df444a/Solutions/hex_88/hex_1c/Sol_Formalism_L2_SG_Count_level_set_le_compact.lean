-- Prove2me | solution 1 for Formalism.L2.SG.Count.level_set_le_compact
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:20.206371+00:00
-- url     : https://prove2.me/submissions/03fd7a3f-a077-4cd8-9e49-456da29d85dd

import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

theorem solution {D : Formalism.BasicNotions.D7}
    (X : Formalism.L2.SG.HidaSetting.HidaSetting D) :
    X.K2 ⊆ X.B.I.Kset := by
  intro x hx
  exact hx.1
