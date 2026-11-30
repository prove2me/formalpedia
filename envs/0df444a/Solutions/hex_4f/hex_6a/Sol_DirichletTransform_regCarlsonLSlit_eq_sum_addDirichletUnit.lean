-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_eq_sum_addDirichletUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:04:38.039773+00:00
-- url     : https://prove2.me/submissions/98b14e01-f60d-44be-9ce8-438629a7ad1f

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Theorems.hex_72.hex_17.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_L
public import Theorems.hex_95.hex_d2.Thm_DirichletTransform_regCarlsonRSlit_eq_sum_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t b z = ∑ i, b i * regCarlsonLSlit t (addDirichletUnit b i) z := by
  have h := hasDerivAt_regCarlsonRSlit_L t b hz
  have heq : (fun s => regCarlsonRSlit s b z) =
      (fun s => ∑ i, b i * regCarlsonRSlit s (addDirichletUnit b i) z) :=
    funext fun s => regCarlsonRSlit_eq_sum_addDirichletUnit s b hz
  rw [heq] at h
  exact h.unique (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_regCarlsonRSlit_L t (addDirichletUnit b i) hz).const_mul (b i))
end DirichletTransform
