-- Prove2me | solution 1 for PaperI.Split.residual_of_not_mem_Hi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:47:42.729111+00:00
-- url     : https://prove2.me/submissions/6c75fb71-b186-4f95-bbd1-abda4137f4df

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (e : CliqueEdge G) (he : e ∉ Hi G) :
    residual G e = 1 - kappa G e := by
  have h1 : kappa G e < 1 := by
    by_contra h
    exact he (by simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and]; linarith [not_lt.mp h])
  simp only [residual]
  exact max_eq_left (by linarith)
end PaperI.Split
