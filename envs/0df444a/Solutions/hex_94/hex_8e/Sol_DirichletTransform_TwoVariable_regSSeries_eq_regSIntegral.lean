-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regSSeries_eq_regSIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:03:21.426455+00:00
-- url     : https://prove2.me/submissions/0cc6406e-c38c-4137-8d70-19a4b42f3259

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
public import Theorems.hex_7c.hex_73.Thm_DirichletTransform_regCarlsonSSeries_eq_regCarlsonSIntegral


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (b₀ b₁ z₀ z₁ : ℂ)
    (hb : pair b₀ b₁ ∈ mvBetaConvergent) :
    regSSeries b₀ b₁ z₀ z₁ = regSIntegral b₀ b₁ z₀ z₁ :=
  regCarlsonSSeries_eq_regCarlsonSIntegral (pair z₀ z₁) hb
end DirichletTransform.TwoVariable
