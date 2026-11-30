-- Prove2me | solution 1 for Montgomery.mem_cliqueFinset_indG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:26:02.955306+00:00
-- url     : https://prove2.me/submissions/52952968-9884-4750-8817-4aab34ab5ab4

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF
public import Theorems.hex_e6.hex_29.Thm_Montgomery_card_liftF

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}
namespace Montgomery
theorem _root_.solution {T : Finset {x // x ∈ U}} :
    T ∈ (indG G U).cliqueFinset r ↔ liftF U T ∈ G.cliqueFinset r := by
  simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, card_liftF]
  refine and_congr_left' ⟨fun h x hx y hy hxy => ?_, fun h a ha b hb hab => ?_⟩
  · obtain ⟨hxU, hx'⟩ := mem_liftF.1 hx
    obtain ⟨hyU, hy'⟩ := mem_liftF.1 hy
    exact h hx' hy' fun e => hxy (congrArg Subtype.val e)
  · exact h (mem_liftF.2 ⟨a.2, ha⟩) (mem_liftF.2 ⟨b.2, hb⟩) fun e => hab (Subtype.ext e)
end Montgomery
