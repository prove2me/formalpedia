-- Prove2me | solution 2 for SquareMaximality.ClosedWalk.wordEquivSignSets_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.303706+00:00
-- url     : https://prove2.me/submissions/858f8648-9281-4bd3-9bc5-bfb6461ecdb8

import Mathlib
import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
theorem solution (n : ℕ) (ω : Word n) :
    wordEquivSignSets n ω = (firstSignSet ω, secondSignSet ω) := by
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
  | (try unfold wordEquivSignSets; try unfold firstSignSet; try unfold secondSignSet; first | rfl | simp_all | ring | omega | grind | aesop)
