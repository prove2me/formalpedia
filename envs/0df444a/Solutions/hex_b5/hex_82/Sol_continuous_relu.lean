-- Prove2me | solution 1 for continuous_relu
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:06.720501+00:00
-- url     : https://prove2.me/submissions/8391f994-5756-48c3-a82b-9bcb86ef6b43

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution : Continuous relu := by
  apply Continuous.subtype_mk
  apply Continuous.max
  exact continuous_id'
  exact continuous_const
