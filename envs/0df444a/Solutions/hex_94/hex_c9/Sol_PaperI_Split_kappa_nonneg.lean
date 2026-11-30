-- Prove2me | solution 1 for PaperI.Split.kappa_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:43:26.100598+00:00
-- url     : https://prove2.me/submissions/38eafb2c-ebad-4e67-8b18-198bf3eb82b3

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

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
theorem _root_.solution (e : CliqueEdge G) : 0 ≤ kappa G e := by
  apply Finset.sum_nonneg; intro v hv
  exact div_nonneg zero_le_one (sub_nonneg_of_le (by exact_mod_cast Finset.card_pos.mpr ⟨e.1.1, by aesop⟩))
end PaperI.Split
