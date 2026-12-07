-- Prove2me | solution 2 for Erdos266.picks_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:00.117427+00:00
-- url     : https://prove2.me/submissions/dd62a767-8620-4833-b0c9-021a3e9ee983

module
public import Mathlib
public import Definitions.hex_17.hex_79.Def_Erdos266_Enumeration
set_option autoImplicit false
@[expose] public section
public section
open Erdos266
theorem solution (i : ℕ) : picks (i + 1) = picks i ++ [tSeq i] := by 
  rfl
