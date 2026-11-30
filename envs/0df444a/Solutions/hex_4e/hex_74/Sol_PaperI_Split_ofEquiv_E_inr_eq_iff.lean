-- Prove2me | solution 1 for PaperI.Split.ofEquiv.E_inr_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:48:44.134161+00:00
-- url     : https://prove2.me/submissions/d0f8b1e3-c4e1-4bbb-8ba6-ca896b7cfef4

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
omit [Fintype V] [DecidableEq V]
namespace PaperI.Split.ofEquiv
theorem _root_.solution (v w : Fin m) : E (Sum.inr v) = E (Sum.inr w) ↔ v = w := by
  rw [E.injective.eq_iff, Sum.inr.injEq]
end PaperI.Split.ofEquiv
