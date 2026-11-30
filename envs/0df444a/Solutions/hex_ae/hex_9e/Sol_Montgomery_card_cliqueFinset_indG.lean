-- Prove2me | solution 1 for Montgomery.card_cliqueFinset_indG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:21.069456+00:00
-- url     : https://prove2.me/submissions/ae630901-5310-486d-a52d-fe8c193b248b

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_55.hex_a0.Thm_Montgomery_liftF_subset
public import Theorems.hex_48.hex_4f.Thm_Montgomery_liftF_restrF
public import Theorems.hex_41.hex_ea.Thm_Montgomery_restrF_liftF
public import Theorems.hex_73.hex_41.Thm_Montgomery_mem_cliqueFinset_indG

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
theorem _root_.solution :
    #((indG G U).cliqueFinset r) = #{K ∈ G.cliqueFinset r | K ⊆ U} := by
  refine card_nbij' (liftF U) (restrF U) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe] at hT ⊢
    exact mem_filter.2 ⟨mem_cliqueFinset_indG.1 hT, liftF_subset T⟩
  · intro K hK
    simp only [mem_coe] at hK ⊢
    obtain ⟨hKC, hKU⟩ := mem_filter.1 hK
    exact mem_cliqueFinset_indG.2 (by rwa [liftF_restrF hKU])
  · intro T _
    exact restrF_liftF T
  · intro K hK
    exact liftF_restrF (mem_filter.1 hK).2
end Montgomery
