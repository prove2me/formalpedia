-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.separatedMap_binaryRunTag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:44.328784+00:00
-- url     : https://prove2.me/submissions/7f15d06b-c836-44dd-b7b7-7a17ec54a37e

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_df.hex_fc.Thm_MarshallHall_GeneralGrushko_binaryRun_allSame
import Theorems.hex_9b.hex_d2.Thm_MarshallHall_GeneralGrushko_exists_map_inl_of_idx_false
import Theorems.hex_bb.hex_4d.Thm_MarshallHall_GeneralGrushko_exists_map_inr_of_idx_true
import Theorems.hex_3e.hex_5d.Thm_MarshallHall_GeneralGrushko_factorWordProd_map_inl
import Theorems.hex_70.hex_97.Thm_MarshallHall_GeneralGrushko_factorWordProd_map_inr
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : List (Sum G H)} (hv : v ≠ [])
    (hc : v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b)) :
    separatedMap (binaryRunTag v hv) = factorWordProd v := by
  have hall := binaryRun_allSame (G := G) (H := H) hv hc
  unfold binaryRunTag
  split
  · rename_i hhead
    have hidx : ∀ a ∈ v, binarySumIndex (G := G) (H := H) a = false := by
      intro a ha
      simpa [hhead] using hall a ha
    obtain ⟨l, hl⟩ := exists_map_inl_of_idx_false hidx
    rw [hl, factorWordProd_map_inl]
    simp [separatedMap]
  · rename_i hhead
    have hidx : ∀ a ∈ v, binarySumIndex (G := G) (H := H) a = true := by
      intro a ha
      simpa [hhead] using hall a ha
    obtain ⟨l, hl⟩ := exists_map_inr_of_idx_true hidx
    rw [hl, factorWordProd_map_inr]
    simp [separatedMap]
end MarshallHall.GeneralGrushko
