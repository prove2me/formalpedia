-- Prove2me | solution 2 for PermanentRollout.partition_cycle_factorial_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:22.567479+00:00
-- url     : https://prove2.me/submissions/df76fe4c-0b98-4140-bd04-8c835f4240b7

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
theorem solution (t : ℕ) :
    (∑ partition : Finpartition (∅ : Finset (Fin t)),
      ∏ block ∈ partition.parts, (block.card - 1).factorial) =
        (0 : ℕ).factorial := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
