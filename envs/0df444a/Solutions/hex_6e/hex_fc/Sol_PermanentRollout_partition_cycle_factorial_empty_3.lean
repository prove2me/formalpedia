-- Prove2me | solution 3 for PermanentRollout.partition_cycle_factorial_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:22.972265+00:00
-- url     : https://prove2.me/submissions/216e6c86-ea19-421b-934a-19c206c11520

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold factorial; first | rfl | simp_all | ring | omega | grind | aesop)
