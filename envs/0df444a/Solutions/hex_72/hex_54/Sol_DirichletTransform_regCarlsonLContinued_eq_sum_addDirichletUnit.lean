-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_eq_sum_addDirichletUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:47:36.065148+00:00
-- url     : https://prove2.me/submissions/acf934f3-69e5-4a7d-b2bf-dfa7ca65359b

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Theorems.hex_45.hex_a6.Thm_DirichletTransform_hasDerivAt_regCarlsonRContinued_L
public import Theorems.hex_50.hex_58.Thm_DirichletTransform_regCarlsonRContinued_eq_sum_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t z hz b =
      ∑ i, b i * regCarlsonLContinued t z hz (addDirichletUnit b i) := by
  have h := hasDerivAt_regCarlsonRContinued_L t b hz
  have heq : (fun s => regCarlsonRContinued s z hz b) =
      (fun s => ∑ i, b i * regCarlsonRContinued s z hz (addDirichletUnit b i)) :=
    funext fun s => regCarlsonRContinued_eq_sum_addDirichletUnit s b hz
  rw [heq] at h
  exact h.unique (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_regCarlsonRContinued_L t (addDirichletUnit b i) hz).const_mul (b i))
end DirichletTransform
