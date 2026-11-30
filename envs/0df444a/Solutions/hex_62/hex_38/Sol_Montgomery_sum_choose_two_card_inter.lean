-- Prove2me | solution 1 for Montgomery.sum_choose_two_card_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:15.266537+00:00
-- url     : https://prove2.me/submissions/1b58be24-d12c-478e-b318-47765a0f5378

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
    ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K)).choose 2 =
      ∑ e ∈ K'.powersetCard 2, #{K ∈ G.cliqueFinset r | e ⊆ K} := by
  have h : ∀ K : Finset V, (K' ∩ K).powersetCard 2 = (K'.powersetCard 2).filter (· ⊆ K) := by
    intro K
    ext e
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  simp_rw [← card_powersetCard, h, card_filter]
  exact sum_comm
end Montgomery
