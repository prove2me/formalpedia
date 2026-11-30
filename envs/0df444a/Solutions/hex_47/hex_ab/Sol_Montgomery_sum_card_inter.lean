-- Prove2me | solution 1 for Montgomery.sum_card_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:11.947559+00:00
-- url     : https://prove2.me/submissions/df3f6720-46cb-4a47-af14-20c496632382

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (K' : Finset V) :
    ∑ K ∈ G.cliqueFinset r, #(K' ∩ K) = ∑ x ∈ K', zVert r G x := by
  unfold zVert
  simp_rw [← filter_mem_eq_inter, card_filter]
  exact sum_comm
end Montgomery
