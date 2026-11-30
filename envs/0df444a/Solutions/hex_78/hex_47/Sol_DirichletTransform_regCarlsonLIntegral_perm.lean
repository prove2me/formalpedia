-- Prove2me | solution 1 for DirichletTransform.regCarlsonLIntegral_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:28:01.516137+00:00
-- url     : https://prove2.me/submissions/31820c0f-7d67-487c-bc29-56fdc5b602f5

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Theorems.hex_af.hex_8f.Thm_DirichletTransform_regCarlsonDirichletAverage_perm


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b z : ι → ℂ) (σ : Equiv.Perm ι) :
    regCarlsonLIntegral t (b ∘ σ) (z ∘ σ) = regCarlsonLIntegral t b z :=
  regCarlsonDirichletAverage_perm b z (carlsonLKernel t) σ
end DirichletTransform
