-- Prove2me | solution 3 for FairSelling.LemmaFourCounterexample.wn_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.106674+00:00
-- url     : https://prove2.me/submissions/b03d2fd3-80da-4514-a3d6-1fe559e4f7b3

import Mathlib
import Definitions.hex_cc.hex_da.Def_RequestProject_MatchingPhase
import Definitions.hex_fa.hex_6e.Def_RequestProject_LemmaFourNecessity
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.LemmaFourCounterexample
theorem solution : ∑ g, wn g = 150 := by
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
