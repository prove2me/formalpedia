-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_mulRight_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:07:35.84943+00:00
-- url     : https://prove2.me/submissions/33486bed-d41d-4073-b0f0-39b8f037ac2d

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
theorem _root_.solution {A : Type*} [Group A] {n : ℕ}
    (x : Fin n → A) (i j : Fin n) (hij : i ≠ j) :
    NielsenEquivalent x (Function.update x i (x i * (x j)⁻¹)) := by
  let y : Fin n → A := Function.update x j (x j)⁻¹
  let z : Fin n → A := Function.update y i (y i * y j)
  let w : Fin n → A := Function.update z j (z j)⁻¹
  have hxy : NielsenStep x y := NielsenStep.invert j rfl
  have hyz : NielsenStep y z := NielsenStep.mulRight i j hij rfl
  have hzw : NielsenStep z w := NielsenStep.invert j rfl
  have hxyz : NielsenEquivalent x z :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single hxy)
      (Relation.ReflTransGen.single hyz)
  have hxyzw : NielsenEquivalent x w :=
    Relation.ReflTransGen.trans hxyz (Relation.ReflTransGen.single hzw)
  have hw : w = Function.update x i (x i * (x j)⁻¹) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [w, z, y, hij]
    · by_cases hkj : k = j
      · subst k
        simp [w, z, y, hki, hij]
      · simp [w, z, y, hki, hkj, hij]
  rw [← hw]
  exact hxyzw
end MarshallHall.GeneralGrushko
