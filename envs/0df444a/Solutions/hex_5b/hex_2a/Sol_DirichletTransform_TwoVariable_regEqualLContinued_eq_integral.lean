-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regEqualLContinued_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:58:15.565616+00:00
-- url     : https://prove2.me/submissions/dc3680fd-e7ab-43ce-831b-116b24191219

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_8c.hex_07.Thm_DirichletTransform_TwoVariable_hasDerivAt_regEqualRContinued_L
public import Theorems.hex_5b.hex_50.Thm_DirichletTransform_TwoVariable_IsRegEqualRContinuation_unique
public import Theorems.hex_a0.hex_33.Thm_DirichletTransform_TwoVariable_isRegEqualRContinuation_regEqualRContinued
public import Theorems.hex_a1.hex_39.Thm_DirichletTransform_hasDerivAt_carlsonRIntegral_L


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (hβ : 0 < β.re) :
    regEqualLContinued t x y hz β =
      carlsonLIntegral t (pair β β) (pair x y) / Gamma (β + 1 / 2) := by
  have hb : pair β β ∈ mvBetaConvergent := by
    intro i; fin_cases i <;> exact hβ
  have heq : (fun s => regEqualRContinued s x y hz β) =
      (fun s => rIntegral s β β x y / Gamma (β + 1 / 2)) :=
    funext fun s => (isRegEqualRContinuation_regEqualRContinued s x y hz).2 β hβ
  have h := hasDerivAt_regEqualRContinued_L t β x y hz
  rw [heq] at h
  exact h.unique ((hasDerivAt_carlsonRIntegral_L t hb hz).div_const _)
end DirichletTransform.TwoVariable
