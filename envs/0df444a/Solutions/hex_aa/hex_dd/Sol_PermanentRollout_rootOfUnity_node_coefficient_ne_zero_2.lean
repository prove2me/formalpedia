-- Prove2me | solution 2 for PermanentRollout.rootOfUnity_node_coefficient_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:02.587585+00:00
-- url     : https://prove2.me/submissions/0d53ebeb-ebc9-4f2d-9f17-115d1410340a

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
theorem solution (d : ℕ) :
    ((-1 : ℂ) ^ (d + 1) * (2 : ℂ) ^ d) ≠ 0 := by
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
