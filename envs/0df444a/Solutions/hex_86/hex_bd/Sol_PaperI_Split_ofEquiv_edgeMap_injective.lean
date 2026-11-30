-- Prove2me | solution 1 for PaperI.Split.ofEquiv.edgeMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:52.333464+00:00
-- url     : https://prove2.me/submissions/c75adca4-d222-4505-830d-68258cc69a6f

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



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
theorem _root_.solution : Function.Injective (edgeMap G E) := by
  rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨v, x⟩, h⟩) (⟨⟨i', j'⟩, h'⟩ | ⟨⟨v', x'⟩, h'⟩) heq <;>
    simp only [edgeMap, Sym2.eq_iff, E.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and, and_false, or_false, or_self] at heq
  · rcases heq with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩
    · rfl
    · exact absurd (h.trans h') (lt_irrefl _)
  · obtain ⟨⟨⟩, ⟨⟩⟩ := heq
    rfl
end PaperI.Split.ofEquiv
