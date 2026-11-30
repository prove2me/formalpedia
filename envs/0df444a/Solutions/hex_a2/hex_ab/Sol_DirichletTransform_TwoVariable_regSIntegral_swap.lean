-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regSIntegral_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:03:46.736605+00:00
-- url     : https://prove2.me/submissions/2171e163-f8fe-48d6-b4fe-3e76956c8716

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
public import Theorems.hex_50.hex_83.Thm_DirichletTransform_regCarlsonSIntegral_perm


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (b₀ b₁ z₀ z₁ : ℂ) :
    regSIntegral b₁ b₀ z₁ z₀ = regSIntegral b₀ b₁ z₀ z₁ := by
  have h := regCarlsonSIntegral_perm (pair b₀ b₁) (pair z₀ z₁) (Equiv.swap 0 1)
  rw [show pair b₀ b₁ ∘ Equiv.swap 0 1 = pair b₁ b₀ by
      funext i; fin_cases i <;> rfl,
    show pair z₀ z₁ ∘ Equiv.swap 0 1 = pair z₁ z₀ by
      funext i; fin_cases i <;> rfl] at h
  exact h
end DirichletTransform.TwoVariable
