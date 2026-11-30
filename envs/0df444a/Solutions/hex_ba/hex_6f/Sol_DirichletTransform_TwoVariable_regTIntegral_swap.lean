-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regTIntegral_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:04:33.497882+00:00
-- url     : https://prove2.me/submissions/27a5a5f6-01c1-422b-a9a2-6847ff37fb6b

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_ba.hex_43.Thm_DirichletTransform_regCarlsonTIntegral_perm


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (b₀ b₁ x y : ℂ) :
    regTIntegral b₁ b₀ y x = regTIntegral b₀ b₁ x y := by
  have h := regCarlsonTIntegral_perm (pair b₀ b₁) (pair x y) (Equiv.swap 0 1)
  rw [show pair b₀ b₁ ∘ Equiv.swap 0 1 = pair b₁ b₀ by
      funext i; fin_cases i <;> rfl,
    show pair x y ∘ Equiv.swap 0 1 = pair y x by
      funext i; fin_cases i <;> rfl] at h
  exact h
end DirichletTransform.TwoVariable
