-- Prove2me | solution 1 for PaperI.Split.ofEquiv.n_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:49:34.110801+00:00
-- url     : https://prove2.me/submissions/2e344ecb-0750-46b0-b0bc-34497cf6a74b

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
namespace PaperI.Split.ofEquiv
theorem _root_.solution : (Split.ofEquiv G E).n = Fintype.card V := by
  change p + Fintype.card (Fin m) = _
  rw [← Fintype.card_congr E, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
end PaperI.Split.ofEquiv
