-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedLetters_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:10.702382+00:00
-- url     : https://prove2.me/submissions/b2cea3a7-db4c-422d-bf4a-bca5cd2698fa

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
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
theorem _root_.solution (x : G ∗ H) :
    ∀ a ∈ binaryReducedLetters (G := G) (H := H) x,
      a = Sum.inl 1 ∨ a = Sum.inr 1 → False := by
  intro a ha hbad
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  cases hbad with
  | inl h =>
      cases z with
      | mk b z =>
          cases b with
          | false =>
              change G at z
              have hz1 : z = 1 := by
                simpa [binarySigmaToSum] using h
              exact (binaryReducedWord (G := G) (H := H) x).ne_one
                ⟨false, z⟩ hz hz1
          | true => simp_all [binarySigmaToSum]
  | inr h =>
      cases z with
      | mk b z =>
          cases b with
          | false => simp_all [binarySigmaToSum]
          | true =>
              change H at z
              have hz1 : z = 1 := by
                simpa [binarySigmaToSum] using h
              exact (binaryReducedWord (G := G) (H := H) x).ne_one
                ⟨true, z⟩ hz hz1
end MarshallHall.GeneralGrushko
