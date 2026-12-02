-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedLength_factorWordProd_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:11.536033+00:00
-- url     : https://prove2.me/submissions/322c48e5-7002-4501-8a94-f0624817da84

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_80.hex_76.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_prod
import Theorems.hex_58.hex_01.Thm_MarshallHall_GeneralGrushko_word_length_mul_left_le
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
theorem _root_.solution (u : List (Sum G H)) :
    binaryReducedLength (G := G) (H := H) (factorWordProd u) ≤ u.length := by
  classical
  induction u with
  | nil =>
      change (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (binaryToIndexed (factorWordProd ([] : List (Sum G H))))).toList.length ≤ 0
      simp [factorWordProd, Monoid.CoprodI.Word.equiv]
  | cons a u ih =>
      have hword : binaryReducedWord (G := G) (H := H) (factorWordProd (a :: u)) =
          Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
            (binaryLetterToIndexed (G := G) (H := H) a *
              binaryToIndexed (G := G) (H := H) (factorWordProd u)) := by
        apply (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm.injective
        change Monoid.CoprodI.Word.prod
            (binaryReducedWord (G := G) (H := H) (factorWordProd (a :: u))) =
          Monoid.CoprodI.Word.prod
            (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
              (binaryLetterToIndexed (G := G) (H := H) a *
                binaryToIndexed (G := G) (H := H) (factorWordProd u)))
        rw [binaryReducedWord_prod]
        change binaryToIndexed (G := G) (H := H) (factorWordProd (a :: u)) =
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm
            (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
              (binaryLetterToIndexed (G := G) (H := H) a *
                binaryToIndexed (G := G) (H := H) (factorWordProd u)))
        rw [(Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm_apply_apply]
        cases a <;>
          simp [factorWordProd, separatedMap, binaryLetterToIndexed]
      rw [binaryReducedLength, hword]
      cases a with
      | inl g =>
          exact (word_length_mul_left_le (G := G) (H := H) (b := false) g _).trans
            (Nat.succ_le_succ ih)
      | inr h =>
          exact (word_length_mul_left_le (G := G) (H := H) (b := true) h _).trans
            (Nat.succ_le_succ ih)
end MarshallHall.GeneralGrushko
