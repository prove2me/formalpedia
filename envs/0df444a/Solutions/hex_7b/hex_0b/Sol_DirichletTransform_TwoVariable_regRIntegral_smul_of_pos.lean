-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regRIntegral_smul_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:00:00.539834+00:00
-- url     : https://prove2.me/submissions/4df3b020-baaa-4fe3-b4ca-e45dca0c7392

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
public import Theorems.hex_07.hex_f6.Thm_DirichletTransform_regCarlsonRIntegral_smul_of_pos


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t b₀ b₁ x y : ℂ) {a : ℝ} (ha : 0 < a)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regRIntegral t b₀ b₁ ((a : ℂ) * x) ((a : ℂ) * y) =
      (a : ℂ) ^ t * regRIntegral t b₀ b₁ x y := by
  change regCarlsonRIntegral t (pair b₀ b₁)
      (pair ((a : ℂ) * x) ((a : ℂ) * y)) = _
  rw [show pair ((a : ℂ) * x) ((a : ℂ) * y) =
      fun i => (a : ℂ) * pair x y i by funext i; fin_cases i <;> rfl]
  exact DirichletTransform.regCarlsonRIntegral_smul_of_pos t hz ha
end DirichletTransform.TwoVariable
