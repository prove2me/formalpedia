-- Prove2me | solution 4 for Nock.NPR.listPoly_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:06.092969+00:00
-- url     : https://prove2.me/submissions/2527a8fe-264b-4dce-a56d-05e81880f7bb

module
public import Definitions.hex_fd.hex_ff.Def_LeanPool_PureNock_Dyck
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.FieldSimp
public import Definitions.hex_f2.hex_4f.Def_LeanPool_PureNock_NPR
set_option autoImplicit true
@[expose] public section
public section
open Polynomial
open Nock
open Nock.NPR
variable {K : Type*} [Field K]
theorem solution : listPoly ([] : List K) = 0 := by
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
