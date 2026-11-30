-- Prove2me | solution 1 for Falmagne.outflow_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:24:48.899812+00:00
-- url     : https://prove2.me/submissions/2e9c84dc-fba5-42a8-b709-061a14578ec7

module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Definitions.hex_e9.hex_af.Def_EconomicsNextProof_Path
public import Theorems.hex_0a.hex_4a.Thm_Falmagne_pathFlow_nil
public import Theorems.hex_03.hex_61.Thm_Falmagne_pathFlow_cons
attribute [local simp] Falmagne.pathFlow_nil
attribute [local simp] Falmagne.pathFlow_cons

set_option autoImplicit true
@[expose] public section
public section
open Falmagne
variable {X : Type*} [Fintype X] [DecidableEq X]
namespace Falmagne
theorem _root_.solution (q r : X → Finset X → ℝ) (A : Finset X) :
    outflow (fun x B => q x B - r x B) A = outflow q A - outflow r A := by
  simp [outflow, Finset.sum_sub_distrib]
end Falmagne
