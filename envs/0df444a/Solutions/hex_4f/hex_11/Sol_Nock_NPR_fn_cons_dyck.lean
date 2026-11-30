-- Prove2me | solution 1 for Nock.NPR.fn_cons_dyck
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:32:06.922985+00:00
-- url     : https://prove2.me/submissions/9997ad7c-9e5e-4ed4-938c-9e64199b9f83

module
public import Definitions.hex_fd.hex_ff.Def_LeanPool_PureNock_Dyck
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.FieldSimp
public import Definitions.hex_f2.hex_4f.Def_LeanPool_PureNock_NPR
public import Theorems.hex_ba.hex_d3.Thm_Nock_NPR_listPoly_nil
public import Theorems.hex_91.hex_25.Thm_Nock_NPR_leafF_length
public import Theorems.hex_67.hex_5a.Thm_P2M_Nock_NPR___fst_7ffdc8e8ea0e
public import Theorems.hex_a5.hex_54.Thm_P2M_Nock_NPR___snd_fst_ac932a0e2667
public import Theorems.hex_d5.hex_33.Thm_P2M_Nock_NPR___snd_snd_5ccfc40ae445
public import Theorems.hex_3b.hex_e5.Thm_Nock_NPR_leafF_cell
public import Theorems.hex_51.hex_12.Thm_Nock_NPR_Phi3_cons
attribute [local simp] Nock.NPR.listPoly_nil
attribute [local simp] Nock.NPR.leafF_length
attribute [local simp] Nock.NPR.Φ_fst
attribute [local simp] Nock.NPR.Φ_snd_fst
attribute [local simp] Nock.NPR.Φ_snd_snd
attribute [local simp] Nock.NPR.leafF_cell

set_option autoImplicit true
@[expose] public section
public section
open Polynomial
open Nock
open Nock.NPR
variable {K : Type*} [Field K]
namespace Nock.NPR
theorem _root_.solution (l r : Noun) (x : K) :
    (fn (Noun.cell l r) x).2.2
      = x * (fn l x).2.2 + x ^ (2 * l.leaves - 1)
        + x ^ (2 * l.leaves) * (fn r x).2.2 := by
  have h := congrArg (Polynomial.eval x) (Phi3_cons (K := K) l r)
  simpa only [fn, Φ_snd_snd, eval_add, eval_mul, eval_pow, eval_X] using h
end Nock.NPR
