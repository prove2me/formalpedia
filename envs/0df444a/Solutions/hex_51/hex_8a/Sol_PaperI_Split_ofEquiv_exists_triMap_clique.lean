-- Prove2me | solution 1 for PaperI.Split.ofEquiv.exists_triMap_clique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:43.250536+00:00
-- url     : https://prove2.me/submissions/af3d02df-cd90-420f-8df7-a58c0ce8a3bf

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
omit [Fintype V]
namespace PaperI.Split.ofEquiv
theorem _root_.solution {i j k : Fin p} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ T, triMap G E T = {E (Sum.inl i), E (Sum.inl j), E (Sum.inl k)} := by
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact ⟨Sum.inl ⟨(i, j, k), h1, h3⟩, rfl⟩
  · exact ⟨Sum.inl ⟨(i, k, j), h2, h3⟩, by
      ext; simp only [triMap, mem_insert, mem_singleton]; tauto⟩
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · exact ⟨Sum.inl ⟨(k, i, j), h2, h1⟩, by
      ext; simp only [triMap, mem_insert, mem_singleton]; tauto⟩
  · exact ⟨Sum.inl ⟨(j, i, k), h1, h2⟩, by
      ext; simp only [triMap, mem_insert, mem_singleton]; tauto⟩
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · exact ⟨Sum.inl ⟨(j, k, i), h3, h2⟩, by
      ext; simp only [triMap, mem_insert, mem_singleton]; tauto⟩
  · exact ⟨Sum.inl ⟨(k, j, i), h3, h1⟩, by
      ext; simp only [triMap, mem_insert, mem_singleton]; tauto⟩
end PaperI.Split.ofEquiv
