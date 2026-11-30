-- Prove2me | solution 1 for PaperI.Split.ofEquiv.triMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:16.62334+00:00
-- url     : https://prove2.me/submissions/8279a193-1574-46e5-9c47-3db0853b61c4

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_6f.hex_1a.Thm_PaperI_Split_ofEquiv_E_inl_eq_iff
public import Theorems.hex_4e.hex_74.Thm_PaperI_Split_ofEquiv_E_inr_eq_iff
public import Theorems.hex_65.hex_6d.Thm_PaperI_Split_ofEquiv_E_inl_eq_inr_iff
public import Theorems.hex_e4.hex_3b.Thm_PaperI_Split_ofEquiv_E_inr_eq_inl_iff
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
omit [Fintype V]
namespace PaperI.Split.ofEquiv
theorem _root_.solution : Function.Injective (triMap G E) := by
  rintro (⟨⟨a, b, c⟩, h⟩ | ⟨⟨v, x, y⟩, h⟩) (⟨⟨a', b', c'⟩, h'⟩ | ⟨⟨v', x', y'⟩, h'⟩) heq <;>
    have hm := Finset.ext_iff.mp heq <;>
    simp only [triMap, mem_insert, mem_singleton] at hm
  · have h1 := hm (E (Sum.inl a)); have h2 := hm (E (Sum.inl b)); have h3 := hm (E (Sum.inl c))
    have h4 := hm (E (Sum.inl a')); have h5 := hm (E (Sum.inl b'))
    have h6 := hm (E (Sum.inl c'))
    simp only [E_inl_eq_iff, true_or, or_true, true_iff, iff_true] at h1 h2 h3 h4 h5 h6
    obtain ⟨h7, h8⟩ := h; obtain ⟨h9, h10⟩ := h'
    dsimp only at h7 h8 h9 h10
    have : a = a' ∧ b = b' ∧ c = c' := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl
  · have h1 := hm (E (Sum.inr v'))
    simp at h1
  · have h1 := hm (E (Sum.inr v))
    simp at h1
  · have h1 := hm (E (Sum.inr v)); have h2 := hm (E (Sum.inl x)); have h3 := hm (E (Sum.inl y))
    have h4 := hm (E (Sum.inr v')); have h5 := hm (E (Sum.inl x'))
    have h6 := hm (E (Sum.inl y'))
    simp only [E_inl_eq_iff, E_inr_eq_iff, E_inl_eq_inr_iff, E_inr_eq_inl_iff, true_or, or_true,
      true_iff, iff_true, false_or, or_false] at h1 h2 h3 h4 h5 h6
    obtain ⟨h7, -⟩ := h; obtain ⟨h9, -⟩ := h'
    dsimp only at h7 h9
    have : x = x' ∧ y = y' := by omega
    obtain ⟨rfl, rfl⟩ := this
    subst h1
    rfl
end PaperI.Split.ofEquiv
