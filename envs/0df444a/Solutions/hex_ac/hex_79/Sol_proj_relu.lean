-- Prove2me | solution 1 for proj_relu
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:21:20.044887+00:00
-- url     : https://prove2.me/submissions/20d860eb-b6cd-443c-9caf-de3fcaad2e4e

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution {x : ℝ} (h : x > 0) : (relu x).toReal = x := by
  have : max x 0 = x := max_eq_left_of_lt h
  exact this
