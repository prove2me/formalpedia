-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:37.005962+00:00
-- url     : https://prove2.me/submissions/c434b65c-9728-4ca0-b6d7-94001375661a

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_75.hex_54.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_mulRight_inv
import Theorems.hex_de.hex_32.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_trans
import Theorems.hex_d7.hex_64.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_mulLeft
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
theorem _root_.solution {A : Type*} [Group A] {n : ℕ}
    (x : Fin n → A) (i j : Fin n) (hij : i ≠ j) :
    NielsenEquivalent x
      (Function.update x i (x j * x i * (x j)⁻¹)) := by
  let y := Function.update x i (x j * x i)
  have hxy : NielsenEquivalent x y := nielsenEquivalent_mulLeft x i j hij
  have hyz : NielsenEquivalent y
      (Function.update y i (y i * (y j)⁻¹)) :=
    nielsenEquivalent_mulRight_inv y i j hij
  have hxyz := nielsenEquivalent_trans hxy hyz
  have hEq : Function.update y i (y i * (y j)⁻¹) =
      Function.update x i (x j * x i * (x j)⁻¹) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [y, hij, hij.symm, mul_assoc]
    · simp [y, hki, hij]
  rw [hEq] at hxyz
  exact hxyz
end MarshallHall.GeneralGrushko
