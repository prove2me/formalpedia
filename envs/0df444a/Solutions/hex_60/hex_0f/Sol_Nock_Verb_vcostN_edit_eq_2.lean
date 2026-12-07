-- Prove2me | solution 2 for Nock.Verb.vcostN_edit_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:46:52.640787+00:00
-- url     : https://prove2.me/submissions/be357b35-329b-43b1-bd18-436d91ddf36b

module
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_e2.hex_1a.Def_LeanPool_PureNock_PureCompleteHint
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {F : Nat} {l r : Verb} :
    vcostN F (Verb.node .edit l r) = 1 + vcostN F l + vcostN F r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
