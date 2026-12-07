-- Prove2me | solution 2 for Nock.Verb.vcost_slot_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:33.754076+00:00
-- url     : https://prove2.me/submissions/f1866e91-7094-4adc-8db1-f91bb9caff78

module
public import Definitions.hex_74.hex_36.Def_LeanPool_PureNock_PureAgreement
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {F : Nat} {l r : Verb} :
    vcost F (Verb.node .slot l r) = 1 + vcost F l + vcost F r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
