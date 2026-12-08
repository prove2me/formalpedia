-- Prove2me | solution 2 for GJKKL.History.aliveBefore_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:41:40.190223+00:00
-- url     : https://prove2.me/submissions/db86c239-e2f2-4b87-954c-d7f07dc9900e

module
public import Definitions.hex_06.hex_c1.Def_GJKKL_History_Basic
public import Definitions.hex_ed.hex_ed.Def_RequestProject_Pseudorandom_Bernstein
public import Definitions.hex_3b.hex_02.Def_GJKKL_History_Freedman
set_option autoImplicit true
@[expose] public section
public section
open GJKKL GJKKL.History
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem solution (G : List α → Prop) (a : α) (h : List α) :
    AliveBefore G (a :: h) ↔ AliveBefore G h ∧ G h := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
