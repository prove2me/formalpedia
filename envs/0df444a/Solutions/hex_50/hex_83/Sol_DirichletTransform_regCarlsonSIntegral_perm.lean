-- Prove2me | solution 1 for DirichletTransform.regCarlsonSIntegral_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:18:58.038635+00:00
-- url     : https://prove2.me/submissions/71a62106-6190-493e-b766-31412f1d1418

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_7f.hex_8b.Def_Carlson_S_Properties
public import Theorems.hex_af.hex_8f.Thm_DirichletTransform_regCarlsonDirichletAverage_perm


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b z : ι → ℂ) (σ : Equiv.Perm ι) :
    regCarlsonSIntegral (b ∘ σ) (z ∘ σ) = regCarlsonSIntegral b z :=
  regCarlsonDirichletAverage_perm b z exp σ
end DirichletTransform
