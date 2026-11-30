-- Prove2me | solution 1 for Nock.NPR.card_eval_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:30:34.050184+00:00
-- url     : https://prove2.me/submissions/a3c6ae6b-c658-4c1c-bf9a-7a9b3fb88aa3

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
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
namespace Nock.NPR
theorem _root_.solution (q : K[X]) (hq : q ≠ 0) :
    (Finset.univ.filter (fun r : K => q.eval r = 0)).card ≤ q.natDegree := by
  have hset : (Finset.univ.filter (fun r : K => q.eval r = 0)) = q.roots.toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      mem_roots hq, IsRoot.def]
  rw [hset]
  calc q.roots.toFinset.card ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
end Nock.NPR
