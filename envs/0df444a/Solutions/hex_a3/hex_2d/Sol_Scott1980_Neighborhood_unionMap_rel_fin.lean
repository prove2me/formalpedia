-- Prove2me | solution 1 for Scott1980.Neighborhood.unionMap_rel_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:29.490299+00:00
-- url     : https://prove2.me/submissions/0233fa81-408f-4020-be61-fd9ecd07b34e

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
import Theorems.hex_78.hex_e6.Thm_Scott1980_Neighborhood_unionMap_rel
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
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_89.hex_2e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_PDunion
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_37.hex_ed.Thm_Scott1980_Neighborhood_PFmapComb_rel
import Theorems.hex_3f.hex_6a.Thm_Scott1980_Neighborhood_PFmap_rel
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
attribute [local simp] Scott1980.Neighborhood.PFmapComb_rel
attribute [local simp] Scott1980.Neighborhood.PFmap_rel


attribute [local simp] Scott1980.Neighborhood.unionMap_rel

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) {LS : List (List (Set α))} {LY : List (Set α)}
    (hLS : ∀ l ∈ LS, ∀ X ∈ l, V.mem X) (hLY : ∀ Y ∈ LY, V.mem Y) :
    (unionMap V).rel (⋃ l ∈ LS, V.PowerDomain.upSet (⋃ X ∈ l, V.upSet X)) (⋃ Y ∈ LY, V.upSet Y)
      ↔ ∀ l ∈ LS, ∀ X ∈ l, ∃ Y ∈ LY, X ⊆ Y := by
  constructor
  · rintro ⟨-, -, hbody⟩ l hl X hX
    have hXmem : V.mem X := hLS l hl X hX
    have hSinA : (⋃ X ∈ l, V.upSet X) ∈ ⋃ l ∈ LS, V.PowerDomain.upSet (⋃ X ∈ l, V.upSet X) :=
      Set.mem_iUnion₂.mpr ⟨l, hl, (⟨l, hLS l hl, rfl⟩ : V.PDmem _), subset_rfl⟩
    have hXinS : X ∈ ⋃ X' ∈ l, V.upSet X' := (V.mem_PDunion).mpr ⟨X, hX, hXmem, subset_rfl⟩
    obtain ⟨Y, hYB, hXY⟩ := hbody _ hSinA X hXinS
    obtain ⟨Y', hY', hYin⟩ := (V.mem_PDunion).mp hYB
    exact ⟨Y', hY', hXY.trans hYin.2⟩
  · intro hgen
    refine ⟨?_, ⟨LY, hLY, rfl⟩, ?_⟩
    · refine ⟨LS.map (fun l => ⋃ X ∈ l, V.upSet X), ?_, ?_⟩
      · intro S hS
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hS
        exact ⟨l, hLS l hl, rfl⟩
      · ext z
        simp only [Set.mem_iUnion, List.mem_map, exists_prop]
        constructor
        · rintro ⟨l, hl, hz⟩
          exact ⟨_, ⟨l, hl, rfl⟩, hz⟩
        · rintro ⟨S, ⟨l, hl, rfl⟩, hz⟩
          exact ⟨l, hl, hz⟩
    · intro S hS X hX
      obtain ⟨l, hl, hSin⟩ := Set.mem_iUnion₂.mp hS
      have hXin : X ∈ ⋃ X' ∈ l, V.upSet X' := hSin.2 hX
      obtain ⟨X', hX', hXmem⟩ := (V.mem_PDunion).mp hXin
      obtain ⟨Y, hY, hX'Y⟩ := hgen l hl X' hX'
      exact ⟨Y, (V.mem_PDunion).mpr ⟨Y, hY, hLY Y hY, subset_rfl⟩, hXmem.2.trans hX'Y⟩
end Scott1980.Neighborhood
