-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regSSeries_add_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:04:20.743238+00:00
-- url     : https://prove2.me/submissions/b741e66f-0093-4b6c-8be8-ffe2dc736fb3

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
public import Theorems.hex_c7.hex_7f.Thm_DirichletTransform_regCarlsonSSeries_add_const


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (b₀ b₁ z₀ z₁ a : ℂ) :
    regSSeries b₀ b₁ (z₀ + a) (z₁ + a) =
      exp a * regSSeries b₀ b₁ z₀ z₁ := by
  change regCarlsonSSeries (pair (z₀ + a) (z₁ + a)) (pair b₀ b₁) = _
  rw [show pair (z₀ + a) (z₁ + a) = fun i => pair z₀ z₁ i + a by
    funext i; fin_cases i <;> rfl]
  exact regCarlsonSSeries_add_const (pair z₀ z₁) (pair b₀ b₁) a
end DirichletTransform.TwoVariable
