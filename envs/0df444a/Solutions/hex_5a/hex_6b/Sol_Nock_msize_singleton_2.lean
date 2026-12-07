-- Prove2me | solution 2 for Nock.msize_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:59.997957+00:00
-- url     : https://prove2.me/submissions/3f35a614-570c-444a-9dd9-0ab38df3acdc

module
public import Definitions.hex_5d.hex_08.Def_LeanPool_PureNock_Tree
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Ring.Nat
public import Definitions.hex_c0.hex_d4.Def_LeanPool_PureNock_NounValidation
set_option autoImplicit true
@[expose] public section
public section
open Nock
theorem solution (a : Noun) : msize ({a} : Multiset Noun) = a.size := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
