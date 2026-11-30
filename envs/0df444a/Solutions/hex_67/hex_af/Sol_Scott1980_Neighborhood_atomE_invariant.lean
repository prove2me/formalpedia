-- Prove2me | solution 1 for Scott1980.Neighborhood.atomE_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:08.461563+00:00
-- url     : https://prove2.me/submissions/279e5ad2-20cc-4a96-9123-5b9a5e0d7b0b

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_bb.hex_8e.Thm_Scott1980_Neighborhood_atomE_zero
import Theorems.hex_59.hex_85.Thm_Scott1980_Neighborhood_atomE_succ
import Theorems.hex_94.hex_ca.Thm_Scott1980_Neighborhood_atomE_congr
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_a8.hex_fd.Thm_P2M_Scott1980_Neighborhood_split_fst_subset__24b96b1209c5
import Theorems.hex_01.hex_e2.Thm_P2M_Scott1980_Neighborhood_split_snd_subset__9e08957170ac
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
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_fc.hex_6c.Thm_Scott1980_Neighborhood_decodeInt_encodeInt
import Theorems.hex_8c.hex_f8.Thm_Scott1980_Neighborhood_decodeQPairList_encodeQPairList
import Theorems.hex_1e.hex_a5.Thm_Scott1980_Neighborhood_decodeRatPair_encodeRatPair
import Theorems.hex_1f.hex_ee.Thm_Scott1980_Neighborhood_decodeRat_encodeRat
import Theorems.hex_88.hex_94.Thm_Scott1980_Neighborhood_decodeRat_oneCode
import Theorems.hex_75.hex_e1.Thm_Scott1980_Neighborhood_decodeRat_zeroCode
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_2e.hex_f0.Thm_Scott1980_Neighborhood_genAtom_congr
import Theorems.hex_0c.hex_c2.Thm_Scott1980_Neighborhood_genAtom_subset
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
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
attribute [local simp] Scott1980.Neighborhood.atomU_zero
attribute [local simp] Scott1980.Neighborhood.decodeInt_encodeInt
attribute [local simp] Scott1980.Neighborhood.decodeQPairList_encodeQPairList
attribute [local simp] Scott1980.Neighborhood.decodeRatPair_encodeRatPair
attribute [local simp] Scott1980.Neighborhood.decodeRat_encodeRat
attribute [local simp] Scott1980.Neighborhood.decodeRat_oneCode
attribute [local simp] Scott1980.Neighborhood.decodeRat_zeroCode
attribute [local simp] Scott1980.Neighborhood.fixedNbhd_mem
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal


attribute [local simp] Scott1980.Neighborhood.atomE_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution :
    ∀ n, (∀ δ, genAtom X Δ δ n = ∅ ↔ atomE E split X Δ δ n = ∅) ∧
      (∀ δ, atomE E split X Δ δ n = ∅ ∨ E.mem (atomE E split X Δ δ n)) ∧
      (∀ δ δ', (∃ i < n, δ i ≠ δ' i) →
        atomE E split X Δ δ n ∩ atomE E split X Δ δ' n = ∅) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun δ => ?_, fun δ => Or.inr E.master_mem,
      fun δ δ' ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
    show Δ = ∅ ↔ (E.master : Set γ) = ∅
    exact ⟨fun h => absurd h hΔ.ne_empty, fun h => absurd h hEmne.ne_empty⟩
  | succ n ih =>
    obtain ⟨ihmatch, ihmem, ihdisj⟩ := ih
    refine ⟨fun δ => ?_, fun δ => ?_, fun δ δ' ⟨i, hi, hne⟩ => ?_⟩
    · have hspec := hsplit (ihmatch δ) (ihmem δ) (X n)
      rw [atomE_succ]
      by_cases hδ : δ n = true
      · rw [show genAtom X Δ δ (n + 1) = genAtom X Δ δ n ∩ X n from by simp [genAtom, hδ]]
        simp only [hδ, if_true]
        exact hspec.2.2.1
      · rw [Bool.not_eq_true] at hδ
        have hsub := genAtom_subset X Δ δ n
        rw [show genAtom X Δ δ (n + 1) = genAtom X Δ δ n \ X n from by
          have heq : genAtom X Δ δ (n + 1) = genAtom X Δ δ n ∩ (Δ \ X n) := by simp [genAtom, hδ]
          rw [heq]
          ext x; constructor
          · rintro ⟨hx1, -, hx2⟩; exact ⟨hx1, hx2⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨hx1, hsub hx1, hx2⟩]
        simp only [hδ]
        exact hspec.2.2.2.1
    · have hspec := hsplit (ihmatch δ) (ihmem δ) (X n)
      rw [atomE_succ]
      by_cases hδ : δ n = true
      · simp only [hδ, if_true]; exact hspec.1
      · simp only [hδ]; exact hspec.2.1
    · by_cases hagree : ∀ j < n, δ j = δ' j
      · have hδn : δ n ≠ δ' n := by
          intro heq
          exact hne (by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · exact hagree i hi'
            · exact heq)
        have hA : genAtom X Δ δ n = genAtom X Δ δ' n := genAtom_congr X Δ hagree
        have hB : atomE E split X Δ δ n = atomE E split X Δ δ' n := atomE_congr E split X Δ hagree
        have hspec := hsplit (ihmatch δ) (ihmem δ) (X n)
        rw [atomE_succ, atomE_succ, hA, hB]
        have hIJ := hspec.2.2.2.2.2
        rcases Bool.eq_false_or_eq_true (δ n) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (δ' n) with h2 | h2 <;>
          simp_all [Set.inter_comm]
      · push Not at hagree
        obtain ⟨j, hj, hjne⟩ := hagree
        have hd : atomE E split X Δ δ n ∩ atomE E split X Δ δ' n = ∅ := ihdisj δ δ' ⟨j, hj, hjne⟩
        have h1 : atomE E split X Δ δ (n + 1) ⊆ atomE E split X Δ δ n := by
          rw [atomE_succ]
          by_cases hδ : δ n = true
          · simp only [hδ, if_true]; exact split_fst_subset' hsplit (ihmatch δ) (ihmem δ) (X n)
          · simp only [hδ]; exact split_snd_subset' hsplit (ihmatch δ) (ihmem δ) (X n)
        have h2 : atomE E split X Δ δ' (n + 1) ⊆ atomE E split X Δ δ' n := by
          rw [atomE_succ]
          by_cases hδ' : δ' n = true
          · simp only [hδ', if_true]; exact split_fst_subset' hsplit (ihmatch δ') (ihmem δ') (X n)
          · simp only [hδ']; exact split_snd_subset' hsplit (ihmatch δ') (ihmem δ') (X n)
        exact Set.subset_eq_empty (Set.inter_subset_inter h1 h2) hd
end Scott1980.Neighborhood
