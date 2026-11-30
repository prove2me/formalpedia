-- Prove2me | solution 1 for PaperI.Split.ofEquiv.edgeMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:45:11.942532+00:00
-- url     : https://prove2.me/submissions/58f78e17-7bdc-4eb9-a83f-8b092c5496b5

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [DecidableEq V]
include hcl
namespace PaperI.Split.ofEquiv
theorem _root_.solution (e : (Split.ofEquiv G E).Edge) : edgeMap G E e ∈ G.edgeFinset := by
  rcases e with ⟨⟨i, j⟩, h⟩ | ⟨⟨v, x⟩, h⟩
  · exact SimpleGraph.mem_edgeFinset.mpr (hcl i j (ne_of_lt h))
  · exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp h).2
end PaperI.Split.ofEquiv
