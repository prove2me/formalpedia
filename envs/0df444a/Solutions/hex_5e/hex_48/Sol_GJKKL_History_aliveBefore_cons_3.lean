-- Prove2me | solution 3 for GJKKL.History.aliveBefore_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:47:41.216488+00:00
-- url     : https://prove2.me/submissions/54314450-4e41-4c52-a5c1-a3647e1119a0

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold AliveBefore; first | tauto | simp_all | grind | aesop)
