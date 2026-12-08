-- Prove2me | solution 3 for ValueAwareRR.normalizedPrefixOne_scaling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:30:18.481261+00:00
-- url     : https://prove2.me/submissions/95df01a3-de50-4b4d-9056-5a790e9834f2

import Mathlib
import Definitions.hex_ab.hex_54.Def_ValueAwareRR_ProxyCounterexample
set_option autoImplicit true
open ValueAwareRR
theorem solution (m : ℚ) (o : SignedOrder) :
    normalizedPrefixOne m o = normalizationScale m * prefixOne m o := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold normalizedPrefixOne; try unfold normalizationScale; try unfold prefixOne; first | rfl | ring | abel | norm_num | simp_all | grind)
