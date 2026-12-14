-- Prove2me | solution 3 for Erdos266.picks_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:48.314465+00:00
-- url     : https://prove2.me/submissions/911d1c24-5370-4c1c-a8e3-7d781188a88b

module
public import Mathlib
public import Definitions.hex_17.hex_79.Def_Erdos266_Enumeration
set_option autoImplicit false
@[expose] public section
public section
open Erdos266
theorem solution (i : ℕ) : picks (i + 1) = picks i ++ [tSeq i] := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold picks; try unfold tSeq; first | rfl | omega | ring | norm_num | simp_all | grind)
