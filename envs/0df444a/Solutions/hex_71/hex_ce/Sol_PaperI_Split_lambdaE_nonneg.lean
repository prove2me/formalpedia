-- Prove2me | solution 1 for PaperI.Split.lambdaE_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:15.254531+00:00
-- url     : https://prove2.me/submissions/addf7664-6346-408b-9b49-327c19a1f0cb

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_94.hex_c9.Thm_PaperI_Split_kappa_nonneg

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
theorem _root_.solution (e : CliqueEdge G) : 0 ≤ lambdaE G e := by
  unfold Split.lambdaE
  split_ifs <;> norm_num [Split.kappa_nonneg]
end PaperI.Split
