-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_factorWordProd_eq_of_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:14:02.336037+00:00
-- url     : https://prove2.me/submissions/0e1d68e6-8241-461a-8389-d819b6284ff1

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_98.hex_1c.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_binaryReducedLength
import Theorems.hex_50.hex_ef.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_factorWordProd_of_reduced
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
theorem _root_.solution {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b)) :
    factorWordLength (factorWordProd u) = u.length := by
  rw [factorWordLength_eq_binaryReducedLength,
    binaryReducedLength,
    binaryReducedWord_factorWordProd_of_reduced (u := u) hne hchain]
  simp
end MarshallHall.GeneralGrushko
