-- Prove2me | solution 1 for Scott1980.Neighborhood.transfer_inter_eq_iffE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:13:50.864646+00:00
-- url     : https://prove2.me/submissions/6c06029f-d64c-4bfd-9cd2-1ae572089acd

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_d3.hex_0d.Thm_Scott1980_Neighborhood_transfer_subset_iffE
import Theorems.hex_42.hex_3a.Thm_Scott1980_Neighborhood_transfer_double_subset_iffE
import Theorems.hex_9d.hex_a1.Thm_Scott1980_Neighborhood_YseqE_subset_master
import Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (i j k : ℕ) (hi : X i ⊆ Δ) (_hj : X j ⊆ Δ) (hk : X k ⊆ Δ) :
    X i ∩ X j = X k ↔ YseqE E split X Δ i ∩ YseqE E split X Δ j = YseqE E split X Δ k := by
  have h1 : X k ⊆ X i ↔ YseqE E split X Δ k ⊆ YseqE E split X Δ i := by
    have := transfer_subset_iffE E split X Δ hΔ hEmne hsplit k i
    rwa [Set.inter_eq_self_of_subset_right hk,
      Set.inter_eq_self_of_subset_right (YseqE_subset_master E split X Δ hΔ hEmne hsplit k)] at this
  have h2 : X k ⊆ X j ↔ YseqE E split X Δ k ⊆ YseqE E split X Δ j := by
    have := transfer_subset_iffE E split X Δ hΔ hEmne hsplit k j
    rwa [Set.inter_eq_self_of_subset_right hk,
      Set.inter_eq_self_of_subset_right (YseqE_subset_master E split X Δ hΔ hEmne hsplit k)] at this
  have h3 : X i ∩ X j ⊆ X k ↔
      YseqE E split X Δ i ∩ YseqE E split X Δ j ⊆ YseqE E split X Δ k := by
    have := transfer_double_subset_iffE E split X Δ hΔ hEmne hsplit i j k
    rwa [Set.inter_eq_self_of_subset_right hi,
      Set.inter_eq_self_of_subset_right (YseqE_subset_master E split X Δ hΔ hEmne hsplit i)] at this
  constructor
  · intro heq
    have hki : X k ⊆ X i := heq ▸ Set.inter_subset_left
    have hkj : X k ⊆ X j := heq ▸ Set.inter_subset_right
    have hijk : X i ∩ X j ⊆ X k := heq ▸ subset_rfl
    exact Set.Subset.antisymm (h3.mp hijk) (Set.subset_inter (h1.mp hki) (h2.mp hkj))
  · intro heq
    have hki : YseqE E split X Δ k ⊆ YseqE E split X Δ i := heq ▸ Set.inter_subset_left
    have hkj : YseqE E split X Δ k ⊆ YseqE E split X Δ j := heq ▸ Set.inter_subset_right
    have hijk : YseqE E split X Δ i ∩ YseqE E split X Δ j ⊆ YseqE E split X Δ k :=
      heq ▸ subset_rfl
    exact Set.Subset.antisymm (h3.mpr hijk) (Set.subset_inter (h1.mpr hki) (h2.mpr hkj))
end Scott1980.Neighborhood
