-- Prove2me | solution 3 for boolGamePayoff_eq_boolTestExpectation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:22:07.693481+00:00
-- url     : https://prove2.me/submissions/ce5f73f2-40d8-4cb0-adfa-3e1f7019e292

module
public import Definitions.hex_5e.hex_a6.Def_LeanPool_FormalLearningTheory_PureMath_ApproxMinimax
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_7f.hex_f4.Def_LeanPool_FormalLearningTheory_PureMath_FiniteVCApprox
set_option autoImplicit true
@[expose] public section
public section
open Finset
noncomputable section
theorem solution
    {R : Type*} [Fintype R]
    {C : Type*} (M : R → C → Bool) (p : FinitePMF R) (c : C) :
    boolGamePayoff M p c = boolTestExpectation p (fun r => M r c) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold boolGamePayoff; try unfold boolTestExpectation; first | rfl | ring | abel | norm_num | simp_all | grind)
