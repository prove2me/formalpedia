-- Prove2me | solution 1 for PaperI.Split.kappa_eq_zero_of_q_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:03.983472+00:00
-- url     : https://prove2.me/submissions/e3efaaac-855a-4128-a4b2-a549b2accf70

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
theorem _root_.solution (hq : G.q = 0) (e : CliqueEdge G) : kappa G e = 0 := by
  unfold Split.kappa
  refine Finset.sum_eq_zero fun v hv => ?_
  simp only [Split.q, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_le] at hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have h2 := Finset.card_le_card (show ({e.val.1, e.val.2} : Finset _) ⊆ G.N v by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hv.1, hv.2])
  rw [Finset.card_pair e.2.ne] at h2
  have := hq (x := v)
  omega
end PaperI.Split
