-- Prove2me | solution 2 for ValueAwareRR.normalizedPrefixOne_scaling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:50:54.529097+00:00
-- url     : https://prove2.me/submissions/ed0d8253-cb57-4e8d-9ef6-abcd4a1fd3b7

import Mathlib
import Definitions.hex_ab.hex_54.Def_ValueAwareRR_ProxyCounterexample
set_option autoImplicit true
open ValueAwareRR
theorem solution (m : ℚ) (o : SignedOrder) :
    normalizedPrefixOne m o = normalizationScale m * prefixOne m o := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
