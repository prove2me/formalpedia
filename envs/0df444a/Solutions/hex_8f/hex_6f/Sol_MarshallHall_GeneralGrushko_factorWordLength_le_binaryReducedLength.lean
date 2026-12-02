-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_le_binaryReducedLength
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:13.47636+00:00
-- url     : https://prove2.me/submissions/88aec539-9618-491f-8482-9688871af7b3

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_fa.hex_06.Thm_MarshallHall_GeneralGrushko_factorWordProd_binaryReducedLetters
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_56.hex_2b.Thm_MarshallHall_GeneralGrushko_factorWordLength_wordProd_le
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
theorem _root_.solution (x : G ∗ H) :
    factorWordLength x ≤ binaryReducedLength x := by
  let u := binaryReducedLetters (G := G) (H := H) x
  have hu : factorWordProd u = x := by
    simpa [u] using factorWordProd_binaryReducedLetters (G := G) (H := H) x
  calc
    factorWordLength x = factorWordLength (factorWordProd u) := by rw [hu]
    _ ≤ u.length := factorWordLength_wordProd_le u
    _ = binaryReducedLength x := by
      simp [u, binaryReducedLength, binaryReducedLetters]
end MarshallHall.GeneralGrushko
