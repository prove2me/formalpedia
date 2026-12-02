-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:30.464469+00:00
-- url     : https://prove2.me/submissions/e097beac-af74-4e24-b59e-2b765a3477a0

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_75.hex_54.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_mulRight_inv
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
    {x y : Fin n → A} (h : NielsenEquivalent x y) :
    NielsenEquivalent y x := by
  have step_symm : ∀ {u v : Fin n → A}, NielsenStep u v →
      NielsenEquivalent v u := by
    intro u v hstep
    cases hstep with
    | perm e hEq =>
        subst v
        apply Relation.ReflTransGen.single
        apply NielsenStep.perm e.symm
        funext i
        simp [Function.comp_apply]
    | invert i hEq =>
        subst v
        apply Relation.ReflTransGen.single
        apply NielsenStep.invert i
        funext k
        by_cases hki : k = i
        · subst k
          simp
        · simp [hki]
    | mulRight i j hij hEq =>
        have hback := nielsenEquivalent_mulRight_inv v i j hij
        have hEqBack : Function.update v i (v i * (v j)⁻¹) = u := by
          rw [hEq]
          funext k
          by_cases hki : k = i
          · subst k
            simp [hij, hij.symm]
          · by_cases hkj : k = j
            · subst k
              simp [hki, hij, hij.symm]
            · simp [hEq, hki, hkj]
        rw [hEqBack] at hback
        exact hback
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | single hstep => exact step_symm hstep
  | trans h₁ h₂ ih₁ ih₂ => exact Relation.ReflTransGen.trans ih₂ ih₁
end MarshallHall.GeneralGrushko
