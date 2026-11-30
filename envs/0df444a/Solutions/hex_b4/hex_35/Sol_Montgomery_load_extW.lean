-- Prove2me | solution 1 for Montgomery.load_extW
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:38:20.705154+00:00
-- url     : https://prove2.me/submissions/5abbeb95-aba0-4365-9c2b-018c70444e4e

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF
public import Theorems.hex_ce.hex_7b.Thm_Montgomery_mem_restrF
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
theorem _root_.solution (ψ : Finset {x // x ∈ U} → ℝ) {p q : V} (hp : p ∈ U) (hq : q ∈ U) :
    load r G (extW ψ) p q = load r (indG G U) ψ ⟨p, hp⟩ ⟨q, hq⟩ := by
  unfold load
  have e : ∑ K ∈ G.cliqueFinset r with p ∈ K ∧ q ∈ K, extW ψ K =
      ∑ K ∈ G.cliqueFinset r with (p ∈ K ∧ q ∈ K) ∧ K ⊆ U, ψ (restrF U K) := by
    conv_rhs => rw [← filter_filter, sum_filter]
    rfl
  rw [e]
  refine sum_nbij' (restrF U) (liftF U) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro K hK
    obtain ⟨hKC, ⟨hpK, hqK⟩, hKU⟩ := mem_filter.1 hK
    refine mem_filter.2 ⟨mem_cliqueFinset_indG.2 (by rwa [liftF_restrF hKU]), ?_, ?_⟩
    · exact mem_restrF.2 hpK
    · exact mem_restrF.2 hqK
  · intro T hT
    obtain ⟨hTC, hpT, hqT⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨mem_cliqueFinset_indG.1 hTC, ⟨mem_liftF.2 ⟨hp, hpT⟩,
      mem_liftF.2 ⟨hq, hqT⟩⟩, liftF_subset T⟩
  · intro K hK
    exact liftF_restrF (mem_filter.1 hK).2.2
  · intro T _
    exact restrF_liftF T
end Montgomery
