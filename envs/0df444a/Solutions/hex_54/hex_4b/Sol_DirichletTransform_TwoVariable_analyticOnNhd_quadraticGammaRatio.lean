-- Prove2me | solution 1 for DirichletTransform.TwoVariable.analyticOnNhd_quadraticGammaRatio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:55.751027+00:00
-- url     : https://prove2.me/submissions/880a47f4-e0b7-4030-a324-b5c5af45ef33

module
public import Definitions.hex_7a.hex_a6.Def_Carlson_TwoVariable_Quadratic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd
public import Theorems.hex_ef.hex_f0.Thm_DirichletTransform_IsRegCarlsonRContinuation_analyticOnNhd


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution : AnalyticOnNhd ℂ quadraticGammaRatio univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  have he : Differentiable ℂ (fun β : ℂ => 1 - 2 * β) :=
    (differentiable_const (1 : ℂ)).sub ((differentiable_const (2 : ℂ)).mul differentiable_id)
  have hp : Differentiable ℂ (fun β : ℂ => (2 : ℂ) ^ (1 - 2 * β)) :=
    fun β => (he β).const_cpow (Or.inl two_ne_zero)
  exact ((hp.mul_const (Real.sqrt Real.pi : ℂ)).mul differentiable_one_div_Gamma).differentiableOn
end DirichletTransform.TwoVariable
