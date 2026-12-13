-- Prove2me | solution 2 for Sendov.unpackN_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:09.777344+00:00
-- url     : https://prove2.me/submissions/b60eb5bf-0eb4-4606-9fa2-1b5c0e958711

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_da.hex_c3.Def_Sendov_FiniteRange_Pack
set_option autoImplicit false
open Sendov
theorem solution (b x : ℕ) : unpackN b 0 x = [] := by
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
  | (try unfold unpackN; first | rfl | simp_all | ring | omega | grind | aesop)
