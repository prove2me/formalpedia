-- Prove2me | solution 1 for Scott1980.Neighborhood.V_no_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:40.54361+00:00
-- url     : https://prove2.me/submissions/c39efeab-cb0b-4a43-9d95-6fcd840c0c0a

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Theorems.hex_2a.hex_e3.Thm_Scott1980_Neighborhood_levelSet_nonempty_iff
import Theorems.hex_84.hex_46.Thm_Scott1980_Neighborhood_levelSet_inter_same_level
import Theorems.hex_fa.hex_7d.Thm_Scott1980_Neighborhood_levelSet_union_same_level
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.fixedNbhd_mem
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set ℕ} (hX : V.mem X) :
    ∃ Y Z : Set ℕ, V.mem Y ∧ V.mem Z ∧ Y ∩ Z = ∅ ∧ Y ∪ Z = X ∧ Y ≠ X ∧ Z ≠ X := by
  obtain ⟨k, m, rfl, hne⟩ := hX
  obtain ⟨ℓ₀, hℓ₀, hbit⟩ := levelSet_nonempty_iff.mp hne
  have hstep : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  have hℓ₀2 : ℓ₀ < 2 ^ (k + 1) := by omega
  have hℓ₀' : ℓ₀ + 2 ^ k < 2 ^ (k + 1) := by omega
  set M := upsample k (k + 1) m with hM
  have hXM : levelSet k m = levelSet (k + 1) M := (levelSet_upsample (Nat.le_succ k)).symm
  have hMℓ₀ : M.testBit ℓ₀ = true := by
    rw [hM, testBit_upsample hℓ₀2, Nat.mod_eq_of_lt hℓ₀]; exact hbit
  have hMℓ₀' : M.testBit (ℓ₀ + 2 ^ k) = true := by
    rw [hM, testBit_upsample hℓ₀', Nat.add_mod_right, Nat.mod_eq_of_lt hℓ₀]; exact hbit
  set Y := levelSet (k + 1) (2 ^ ℓ₀) with hYdef
  set Z := levelSet (k + 1) (M ^^^ 2 ^ ℓ₀) with hZdef
  have hYmem : V.mem Y := ⟨k + 1, 2 ^ ℓ₀, rfl, levelSet_nonempty_iff.mpr ⟨ℓ₀, hℓ₀2, by simp⟩⟩
  have hZmem : V.mem Z := ⟨k + 1, M ^^^ 2 ^ ℓ₀, rfl,
    levelSet_nonempty_iff.mpr ⟨ℓ₀ + 2 ^ k, hℓ₀', by
      rw [Nat.testBit_xor, hMℓ₀']; simp⟩⟩
  have hInter : Y ∩ Z = ∅ := by
    rw [hYdef, hZdef, levelSet_inter_same_level]
    ext n
    simp only [mem_levelSet, Set.mem_empty_iff_false, iff_false, Nat.testBit_and, Bool.and_eq_true]
    rintro ⟨h1, h2⟩
    have hpos : n % 2 ^ (k + 1) = ℓ₀ := by
      by_contra hne'
      rw [Nat.testBit_two_pow] at h1
      exact hne' (of_decide_eq_true h1).symm
    rw [hpos, Nat.testBit_xor, hMℓ₀] at h2
    simp at h2
  have hUnion : Y ∪ Z = levelSet k m := by
    rw [hYdef, hZdef, levelSet_union_same_level, hXM]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor]
    rcases eq_or_ne i ℓ₀ with rfl | hi
    · simp [hMℓ₀]
    · simp [Ne.symm hi]
  have hYne : Y.Nonempty := (levelSet_nonempty_iff (k := k + 1) (m := 2 ^ ℓ₀)).mpr ⟨ℓ₀, hℓ₀2, by simp⟩
  have hZne : Z.Nonempty := (levelSet_nonempty_iff (k := k + 1) (m := M ^^^ 2 ^ ℓ₀)).mpr
    ⟨ℓ₀ + 2 ^ k, hℓ₀', by
      rw [Nat.testBit_xor, hMℓ₀']; simp⟩
  refine ⟨Y, Z, hYmem, hZmem, hInter, hUnion, ?_, ?_⟩
  · intro hEq
    apply hZne.ne_empty
    have hZsub : Z ⊆ Y := by rw [hEq]; exact hUnion ▸ Set.subset_union_right
    rw [← hInter, Set.inter_eq_right.mpr hZsub]
  · intro hEq
    apply hYne.ne_empty
    have hYsub : Y ⊆ Z := by rw [hEq]; exact hUnion ▸ Set.subset_union_left
    rw [← hInter, Set.inter_eq_left.mpr hYsub]
end Scott1980.Neighborhood
