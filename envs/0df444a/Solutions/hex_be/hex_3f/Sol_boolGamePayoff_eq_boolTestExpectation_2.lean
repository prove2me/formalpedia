-- Prove2me | solution 2 for boolGamePayoff_eq_boolTestExpectation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:25.451116+00:00
-- url     : https://prove2.me/submissions/30546aed-9d99-44d9-882d-4d61508bbbe1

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
