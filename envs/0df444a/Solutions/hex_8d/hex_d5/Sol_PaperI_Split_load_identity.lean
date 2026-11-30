-- Prove2me | solution 1 for PaperI.Split.load_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:56.520037+00:00
-- url     : https://prove2.me/submissions/db1e65d7-8d51-4553-a66b-4d9b84a8b8ec

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_4c.hex_65.Thm_PaperI_Split_load_fubini
public import Theorems.hex_b1.hex_a3.Thm_PaperI_Split_sum_term_eq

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
theorem _root_.solution :
    (∑ e : CliqueEdge G, kappa G e) = (bge2 G : ℝ) / 2 :=
  (load_fubini G).trans (sum_term_eq G)
end PaperI.Split
