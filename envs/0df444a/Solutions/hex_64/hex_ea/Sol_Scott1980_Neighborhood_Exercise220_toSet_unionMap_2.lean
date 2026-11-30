-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise220.toSet_unionMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:26:47.852151+00:00
-- url     : https://prove2.me/submissions/276038e4-cc3b-4f41-a989-3503fcd0ffd9

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
import Theorems.hex_76.hex_7e.Thm_Scott1980_Neighborhood_Exercise220_mem_predSet
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise220.mem_predSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise220
theorem _root_.solution (x y : powerSet.Element) :
    toSet (unionMap.toElementMap₂ x y) = toSet x ∪ toSet y := by
  ext k
  simp only [mem_toSet, ApproximableMap₂.mem_toElementMap₂, Set.mem_union]
  constructor
  · rintro ⟨X, Y, hxX, hyY, _, _, _, hsub⟩
    by_cases hkX : k ∈ X
    · refine Or.inr ?_
      have hkY : k ∉ Y := fun hkY => (hsub ⟨hkX, hkY⟩) rfl
      exact y.up_mem hyY (mem_compl_singleton k) (Set.subset_compl_singleton_iff.mpr hkY)
    · exact Or.inl (x.up_mem hxX (mem_compl_singleton k) (Set.subset_compl_singleton_iff.mpr hkX))
  · rintro (hkx | hky)
    · exact ⟨{k}ᶜ, Set.univ, hkx, y.master_mem, mem_compl_singleton k, powerSet.master_mem,
        mem_compl_singleton k, Set.inter_subset_left⟩
    · exact ⟨Set.univ, {k}ᶜ, x.master_mem, hky, powerSet.master_mem, mem_compl_singleton k,
        mem_compl_singleton k, Set.inter_subset_right⟩
end Scott1980.Neighborhood.Exercise220
