-- Prove2me | solution 1 for PaperI.Sanity.star_isSplit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:10:06.962597+00:00
-- url     : https://prove2.me/submissions/e043069b-61be-4f4c-99bd-51830432fac7

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : IsSplit star :=
  ⟨{ clique := {0}, independent := {x | x ≠ 0},
     isClique := Set.pairwise_singleton _ _,
     isIndepSet := by
       intro a ha b hb _ h
       rw [star, SimpleGraph.fromRel_adj] at h
       rcases h.2 with h | h
       · exact ha h
       · exact hb h,
     disjoint := Set.disjoint_left.mpr fun a ha hb => hb ha,
     cover := by ext x; by_cases hx : x = 0 <;> simp [hx] }⟩
end PaperI.Sanity
