-- Prove2me | solution 2 for Nock.Verb.eval_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:03:51.233469+00:00
-- url     : https://prove2.me/submissions/7311099b-4e67-4565-a143-7978c4406e30

module
public import Definitions.hex_5d.hex_08.Def_LeanPool_PureNock_Tree
public import Definitions.hex_63.hex_58.Def_LeanPool_PureNock_Reference
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
theorem solution (n : Nat) (v : Verb) :
    eval (n + 1) v = match next v with | some v' => eval n v' | none => haltOutcome v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
