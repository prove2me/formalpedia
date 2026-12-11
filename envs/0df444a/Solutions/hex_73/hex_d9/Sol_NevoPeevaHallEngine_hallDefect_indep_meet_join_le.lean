-- Prove2me | solution 1 for NevoPeevaHallEngine.hallDefect_indep_meet_join_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:57:59.779084+00:00
-- url     : https://prove2.me/submissions/d8054fca-8b88-4125-8d27-1808a8b757d3

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_f2.hex_d2.Thm_NevoPeevaHallEngine_finSum_add
import Theorems.hex_46.hex_67.Thm_NevoPeevaHallEngine_finSum_le_of_pointwise
import Theorems.hex_c9.hex_a2.Thm_NevoPeevaHallEngine_hallContrib_meet_join_le

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (X Y : Fin n → Bool) (hX : IsIndep G X) (hY : IsIndep G Y) :
    hallDefect G a (indepMeet X Y) + hallDefect G a (indepJoin G X Y) ≤
      hallDefect G a X + hallDefect G a Y := by
  unfold hallDefect
  rw [← finSum_add, ← finSum_add]
  exact finSum_le_of_pointwise n _ _ (hallContrib_meet_join_le G a X Y hX hY)
