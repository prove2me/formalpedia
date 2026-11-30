-- Prove2me | solution 1 for PaperI.Split.ofEquiv.edgeMap_mem_edgesIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:48.894808+00:00
-- url     : https://prove2.me/submissions/b6a5cde4-7fb5-4068-9384-062a1305f6c3

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_6f.hex_1a.Thm_PaperI_Split_ofEquiv_E_inl_eq_iff
public import Theorems.hex_4e.hex_74.Thm_PaperI_Split_ofEquiv_E_inr_eq_iff
public import Theorems.hex_65.hex_6d.Thm_PaperI_Split_ofEquiv_E_inl_eq_inr_iff
public import Theorems.hex_e4.hex_3b.Thm_PaperI_Split_ofEquiv_E_inr_eq_inl_iff
public import Theorems.hex_c0.hex_21.Thm_PaperI_Split_ofEquiv_edgeMap_mem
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
include hcl
namespace PaperI.Split.ofEquiv
theorem _root_.solution (e : (Split.ofEquiv G E).Edge)
    (T : (Split.ofEquiv G E).Triangle) :
    edgeMap G E e ∈ edgesIn G (triMap G E T) ↔ (Split.ofEquiv G E).edgeMem e T := by
  rw [edgesIn, mem_filter]
  simp only [edgeMap_mem hcl e, true_and]
  rcases e with ⟨⟨i, j⟩, h⟩ | ⟨⟨v, x⟩, h⟩ <;> rcases T with ⟨⟨a, b, c⟩, h'⟩ | ⟨⟨w, y, z⟩, h'⟩ <;>
    simp only [edgeMap, triMap, Sym2.forall_mem_pair, mem_insert, mem_singleton, E_inl_eq_iff,
      E_inr_eq_iff, E_inl_eq_inr_iff, E_inr_eq_inl_iff, false_or, or_false, false_and,
      Split.edgeMem] <;>
    dsimp only at h h' <;> omega
end PaperI.Split.ofEquiv
