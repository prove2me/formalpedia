-- Prove2me | solution 1 for Montgomery.total_extW
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:49.071907+00:00
-- url     : https://prove2.me/submissions/1c5a53bb-f901-4558-a856-3e29c239c4eb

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
theorem _root_.solution (ψ : Finset {x // x ∈ U} → ℝ) :
    total r G (extW ψ) = total r (indG G U) ψ := by
  unfold total
  have e : ∑ K ∈ G.cliqueFinset r, extW ψ K =
      ∑ K ∈ G.cliqueFinset r with K ⊆ U, ψ (restrF U K) := by
    rw [sum_filter]
    rfl
  rw [e]
  refine sum_nbij' (restrF U) (liftF U) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro K hK
    obtain ⟨hKC, hKU⟩ := mem_filter.1 hK
    exact mem_cliqueFinset_indG.2 (by rwa [liftF_restrF hKU])
  · intro T hT
    exact mem_filter.2 ⟨mem_cliqueFinset_indG.1 hT, liftF_subset T⟩
  · intro K hK
    exact liftF_restrF (mem_filter.1 hK).2
  · intro T _
    exact restrF_liftF T
end Montgomery
