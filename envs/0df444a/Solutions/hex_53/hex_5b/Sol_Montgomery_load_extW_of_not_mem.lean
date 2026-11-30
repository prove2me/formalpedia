-- Prove2me | solution 1 for Montgomery.load_extW_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:38:41.495051+00:00
-- url     : https://prove2.me/submissions/300066e3-4190-4e35-9b8a-97d22a38ed4d

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique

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
theorem _root_.solution (ψ : Finset {x // x ∈ U} → ℝ) {p q : V}
    (h : ¬ (p ∈ U ∧ q ∈ U)) : load r G (extW ψ) p q = 0 := by
  unfold load
  refine sum_eq_zero fun K hK => ?_
  obtain ⟨_, hpK, hqK⟩ := mem_filter.1 hK
  unfold extW
  rw [if_neg]
  intro hKU
  exact h ⟨hKU hpK, hKU hqK⟩
end Montgomery
