-- Prove2me | solution 1 for addCircle_coe_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:40:51.505456+00:00
-- url     : https://prove2.me/submissions/af710390-f8a9-40df-9e89-4374884acfb4

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution (x : ℝ) :
    ((x + 1 : ℝ) : AddCircle (1:ℝ)) = (x : AddCircle (1:ℝ)) :=
  AddCircle.coe_add_period 1 x
