-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:23.86589+00:00
-- url     : https://prove2.me/submissions/fe67aa5b-93f6-4ab9-bd78-348cd625e235

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_0e.hex_73.Thm_Scott1980_Neighborhood_atomU_succ
import Theorems.hex_de.hex_cf.Thm_Scott1980_Neighborhood_atomU_invariant
import Theorems.hex_e5.hex_6f.Thm_Scott1980_Neighborhood_split_fst_eq_inter_Yseq
import Theorems.hex_0a.hex_85.Thm_Scott1980_Neighborhood_atomU_subset_master
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.atomU_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) (n : ℕ) :
    atomU split X Δ δ (n + 1) =
      atomU split X Δ δ n ∩ (if δ n then Yseq split X Δ n else U.master \ Yseq split X Δ n) := by
  obtain ⟨hmatch, hmem, -⟩ := atomU_invariant split X Δ hΔ hsplit n
  have hspec := hsplit (hmatch δ) (hmem δ) (X n)
  have hIeq := split_fst_eq_inter_Yseq split X Δ hΔ hsplit δ n
  by_cases hδ : δ n = true
  · rw [atomU_succ, if_pos hδ, if_pos hδ]; exact hIeq
  · rw [atomU_succ, if_neg hδ, if_neg hδ]
    have hJeq : (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).2 =
        atomU split X Δ δ n \ Yseq split X Δ n := by
      have hunion := hspec.2.2.2.2.1
      have hinter := hspec.2.2.2.2.2
      ext x
      constructor
      · intro hxJ
        have hxB : x ∈ atomU split X Δ δ n := hunion ▸ Or.inr hxJ
        refine ⟨hxB, fun hxY => ?_⟩
        have hxI : x ∈ (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).1 :=
          hIeq ▸ Set.mem_inter hxB hxY
        exact absurd (Set.mem_inter hxI hxJ) (by rw [hinter]; simp)
      · rintro ⟨hxB, hxnY⟩
        rw [← hunion] at hxB
        rcases hxB with hxI | hxJ
        · exact absurd (hIeq ▸ hxI : x ∈ atomU split X Δ δ n ∩ Yseq split X Δ n).2 hxnY
        · exact hxJ
    rw [hJeq]
    have hsub := atomU_subset_master split X Δ hΔ hsplit δ n
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, hsub hx1, hx2⟩
    · rintro ⟨hx1, -, hx2⟩; exact ⟨hx1, hx2⟩
end Scott1980.Neighborhood
