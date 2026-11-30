-- Prove2me | solution 1 for DirichletTransform.regCarlsonTIntegral_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:59:01.807973+00:00
-- url     : https://prove2.me/submissions/a088773b-68b2-4a56-b980-d0980e1752fa

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_af.hex_8f.Thm_DirichletTransform_regCarlsonDirichletAverage_perm


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b z : ι → ℂ) (σ : Equiv.Perm ι) :
    regCarlsonTIntegral (b ∘ σ) (z ∘ σ) = regCarlsonTIntegral b z :=
  regCarlsonDirichletAverage_perm b z carlsonTKernel σ
end DirichletTransform
