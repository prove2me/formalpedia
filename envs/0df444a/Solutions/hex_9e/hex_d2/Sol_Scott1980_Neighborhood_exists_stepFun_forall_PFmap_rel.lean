-- Prove2me | solution 1 for Scott1980.Neighborhood.exists_stepFun_forall_PFmap_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:21.494298+00:00
-- url     : https://prove2.me/submissions/1249e2b3-0e28-42b0-a24f-a1774cf4b71e

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Theorems.hex_3f.hex_6a.Thm_Scott1980_Neighborhood_PFmap_rel
import Theorems.hex_e6.hex_02.Thm_Scott1980_Neighborhood_PFmap_rel_fin
import Theorems.hex_1a.hex_1f.Thm_Scott1980_Neighborhood_gather_witnesses
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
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
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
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


attribute [local simp] Scott1980.Neighborhood.PFmap_rel

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap V W) :
    ∀ (L : List (Set (Set α) × Set (Set β))),
      (∀ p ∈ L, V.PDmem p.1 ∧ W.PDmem p.2) → (∀ p ∈ L, (PFmap f).rel p.1 p.2) →
      ∃ M : List (Set α × Set β), (∀ p ∈ M, V.mem p.1 ∧ W.mem p.2) ∧
        (∀ p ∈ M, f.rel p.1 p.2) ∧
        ∀ g : ApproximableMap V W, (∀ p ∈ M, g.rel p.1 p.2) → ∀ p ∈ L, (PFmap g).rel p.1 p.2 := by
  intro L
  induction L with
  | nil => intro _ _; exact ⟨[], by simp, by simp, by simp⟩
  | cons p L ih =>
    intro hL hf
    obtain ⟨hA, hB⟩ := hL p (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨L₁, hL₁, hAeq⟩ := hA
    obtain ⟨L₂, hL₂, hBeq⟩ := hB
    have hrelAB : (PFmap f).rel p.1 p.2 := hf p (List.mem_cons.mpr (Or.inl rfl))
    rw [hAeq, hBeq] at hrelAB
    have hgen := (PFmap_rel_fin f hL₁ hL₂).mp hrelAB
    obtain ⟨M₀, hM₀prop, hM₀wit⟩ := gather_witnesses f L₁ L₂ hgen
    obtain ⟨M, hMmem, hMrel, hMgen⟩ :=
      ih (fun p' hp' => hL p' (List.mem_cons.mpr (Or.inr hp')))
         (fun p' hp' => hf p' (List.mem_cons.mpr (Or.inr hp')))
    refine ⟨M₀ ++ M, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq' | hq'
      · obtain ⟨hq1, hq2, _⟩ := hM₀prop q hq'
        exact ⟨hL₁ q.1 hq1, hL₂ q.2 hq2⟩
      · exact hMmem q hq'
    · intro q hq
      rcases List.mem_append.mp hq with hq' | hq'
      · exact (hM₀prop q hq').2.2
      · exact hMrel q hq'
    · intro g hg p' hp'
      rcases List.mem_cons.mp hp' with rfl | hp''
      · rw [hAeq, hBeq]
        refine (PFmap_rel_fin g hL₁ hL₂).mpr ?_
        intro X hX
        obtain ⟨Y, hY, hmem⟩ := hM₀wit X hX
        exact ⟨Y, hY, hg (X, Y) (List.mem_append.mpr (Or.inl hmem))⟩
      · exact hMgen g (fun q hq => hg q (List.mem_append.mpr (Or.inr hq))) p' hp''
end Scott1980.Neighborhood
