-- Prove2me | solution 2 for InverseZeroSum.Candidate3.baseIndex_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:56.143746+00:00
-- url     : https://prove2.me/submissions/96ea59b7-cbd1-4e91-b0da-192445f2a286

module
public import Mathlib
public import Definitions.hex_4b.hex_2a.Def_InverseZeroSum_Candidate3
set_option autoImplicit true
@[expose] public section
public section
open InverseZeroSum InverseZeroSum.Candidate3
theorem solution (i : Fin 24) :
    (baseIndex i).val = i.val % 8 := by 
  rfl
