-- Prove2me | solution 1 for Scott1980.Neighborhood.stepFun_funListOf_nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:16.600564+00:00
-- url     : https://prove2.me/submissions/769f739a-924c-4d95-b3d6-a0d74bd8e9a7

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_6f.hex_68.Thm_Scott1980_Neighborhood_mem_interList
import Theorems.hex_41.hex_3d.Thm_Scott1980_Neighborhood_interList_mem_of_stepFun_nonempty
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_08.hex_3c.Thm_Scott1980_Neighborhood_leastMap_mem_stepFun
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (el : List ℕ) :
    (stepFun (funListOf P₀ P₁ el) : Set (ApproximableMap V₀ V₁)).Nonempty ↔
      ∀ sub : List ℕ, sub.Sublist el →
        (∃ Z, V₀.mem Z ∧ ∀ e ∈ sub, Z ⊆ P₀.X e.unpair.1) →
          V₁.mem (interList V₁.master (sub.map (fun e => P₁.X e.unpair.2))) := by
  constructor
  · -- forward
    intro h sub hsub hcons
    obtain ⟨Z, hZ, hZle⟩ := hcons
    have hsub' : (sub.map (funPair P₀ P₁)).Sublist (funListOf P₀ P₁ el) := hsub.map _
    have hZle' : ∀ p ∈ sub.map (funPair P₀ P₁), Z ⊆ p.1 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨e, he, rfl⟩ := hp
      exact hZle e he
    have hres := interList_mem_of_stepFun_nonempty h hsub' hZ hZle'
    have hlist : (sub.map (funPair P₀ P₁)).map Prod.snd = sub.map (fun e => P₁.X e.unpair.2) := by
      rw [List.map_map]; rfl
    rwa [hlist] at hres
  · -- backward
    intro hcond
    have hL := funListOf_valid P₀ P₁ el
    have hcons : ∀ {X' : Set α}, V₀.mem X' →
        V₁.mem (interYs V₁.master (funListOf P₀ P₁ el) X') := by
      intro X' hX'
      obtain ⟨nx, hnx⟩ := P₀.surj hX'
      obtain ⟨finc, _, hfinc⟩ := P₀.incl_computable
      let : DecidablePred (fun e : ℕ => X' ⊆ P₀.X e.unpair.1) := fun e =>
        decidable_of_iff (finc (Nat.pair nx e.unpair.1) = 1) (by
          have h := hfinc (Nat.pair nx e.unpair.1)
          simp only [unpair_pair_fst, unpair_pair_snd] at h
          rw [hnx] at h
          exact h.symm)
      set sub : List ℕ := el.filter (fun e => decide (X' ⊆ P₀.X e.unpair.1)) with hsubdef
      have hsub : sub.Sublist el := List.filter_sublist
      have hmem_iff : ∀ e, e ∈ sub ↔ e ∈ el ∧ X' ⊆ P₀.X e.unpair.1 := by
        intro e
        rw [hsubdef, List.mem_filter, decide_eq_true_iff]
      have heq : interYs V₁.master (funListOf P₀ P₁ el) X'
          = interList V₁.master (sub.map (fun e => P₁.X e.unpair.2)) := by
        apply Set.ext; intro z
        rw [mem_interYs, mem_interList]
        constructor
        · rintro ⟨hzb, hall⟩
          refine ⟨hzb, ?_⟩
          intro Y hY
          rw [List.mem_map] at hY
          obtain ⟨e, hesub, rfl⟩ := hY
          have he := (hmem_iff e).mp hesub
          have hpair : funPair P₀ P₁ e ∈ funListOf P₀ P₁ el := List.mem_map.mpr ⟨e, he.1, rfl⟩
          exact hall (funPair P₀ P₁ e) hpair he.2
        · rintro ⟨hzb, hall⟩
          refine ⟨hzb, ?_⟩
          intro p hp hXp
          rw [funListOf, List.mem_map] at hp
          obtain ⟨e, hee, rfl⟩ := hp
          have hesub : e ∈ sub := (hmem_iff e).mpr ⟨hee, hXp⟩
          exact hall (P₁.X e.unpair.2) (List.mem_map.mpr ⟨e, hesub, rfl⟩)
      rw [heq]
      refine hcond sub hsub ⟨X', hX', ?_⟩
      intro e he
      exact ((hmem_iff e).mp he).2
    exact ⟨leastMap (funListOf P₀ P₁ el) hL hcons, leastMap_mem_stepFun hL hcons⟩
end Scott1980.Neighborhood
