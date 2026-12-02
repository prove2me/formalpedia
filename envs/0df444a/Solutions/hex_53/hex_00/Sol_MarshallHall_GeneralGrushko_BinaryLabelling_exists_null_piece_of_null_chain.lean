-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_piece_of_null_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:17:37.007846+00:00
-- url     : https://prove2.me/submissions/3f33c343-e2a4-4dd1-8e5d-5544e3ea7bcf

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_4c.hex_d7.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_separatedMap_symmRunTag
import Theorems.hex_02.hex_5a.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_tags_isChain
import Theorems.hex_58.hex_15.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pathRead_eq_factorWordProd_tags
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_f1.hex_f6.Thm_MarshallHall_GeneralGrushko_factorWordProd_ne_one_of_reduced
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
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
namespace MarshallHall.GeneralGrushko.BinaryLabelling
theorem _root_.solution
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    (hcolors : c.colors.IsChain (fun x y : Bool => x ≠ y))
    (hpieces : c.pieces ≠ [])
    (hread : L.symmPathRead c.path = 1) :
    ∃ r ∈ c.pieces, L.symmPathRead r.path = 1 := by
  by_contra h
  have hpiece_ne : ∀ r ∈ c.pieces, L.symmPathRead r.path ≠ 1 := by
    intro r hr hzero
    exact h ⟨r, hr, hzero⟩
  have htag_ne : ∀ z ∈ c.pieces.map L.symmRunTag,
      z ≠ Sum.inl 1 ∧ z ≠ Sum.inr 1 := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    constructor
    · intro htag
      apply hpiece_ne r hr
      rw [← separatedMap_symmRunTag, htag]
      simp [separatedMap]
    · intro htag
      apply hpiece_ne r hr
      rw [← separatedMap_symmRunTag, htag]
      simp [separatedMap]
  have htags : c.pieces.map L.symmRunTag ≠ [] := by
    simpa using hpieces
  have hprod_ne :
    factorWordProd (G := G) (H := H)
        (c.pieces.map L.symmRunTag) ≠ 1 :=
    factorWordProd_ne_one_of_reduced htag_ne
      (SymmRunChain.tags_isChain L c hcolors) htags
  apply hprod_ne
  rw [← SymmRunChain.pathRead_eq_factorWordProd_tags L c]
  exact hread
end MarshallHall.GeneralGrushko.BinaryLabelling
