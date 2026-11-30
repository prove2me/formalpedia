-- Prove2me | solution 1 for Erdos274.isSimpleGroup_quotient_of_maximal_normal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:42.927304+00:00
-- url     : https://prove2.me/submissions/b540a892-a712-46c5-a32e-66ed5523f423

module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Fintype.Powerset
public import Definitions.hex_da.hex_a8.Def_Erdos274_FiniteGroup_MaximalNormal

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u
namespace Erdos274
theorem _root_.solution {G : Type u} [Group G]
    {L : Subgroup G} [L.Normal] (hne : L ≠ ⊤)
    (hmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → L ≤ N → N = L) :
    IsSimpleGroup (G ⧸ L) := by
  have hnontriv : Nontrivial (G ⧸ L) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ L := by
      by_contra h
      push Not at h
      exact hne (Subgroup.eq_top_iff' L |>.mpr h)
    exact ⟨QuotientGroup.mk x, 1, by
      simpa [QuotientGroup.eq_one_iff] using hx⟩
  refine ⟨fun N hN ↦ ?_⟩
  set M : Subgroup G := N.comap (QuotientGroup.mk' L) with hM_def
  have hMnormal : M.Normal := hN.comap (QuotientGroup.mk' L)
  have hLM : L ≤ M := by
    intro x hx
    simp only [hM_def, Subgroup.mem_comap]
    have h1 : QuotientGroup.mk' L x = 1 := by
      simpa [QuotientGroup.eq_one_iff] using hx
    rw [h1]
    exact N.one_mem
  have hmap : M.map (QuotientGroup.mk' L) = N :=
    Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective L) N
  by_cases hMtop : M = ⊤
  · right
    rw [← hmap, hMtop]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective L)
  · left
    have hML : M = L := hmax M hMnormal hMtop hLM
    rw [← hmap, hML, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
end Erdos274
