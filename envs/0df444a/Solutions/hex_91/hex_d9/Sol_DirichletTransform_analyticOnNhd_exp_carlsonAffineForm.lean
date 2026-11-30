-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_exp_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:26:04.941585+00:00
-- url     : https://prove2.me/submissions/40164afb-aaa1-43d2-9f53-47a408aa81e1

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (u : ι → ℝ) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ exp (carlsonAffineForm z u)) Set.univ := by
  intro z _
  apply analyticAt_cexp.comp
  unfold carlsonAffineForm
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt z)
end DirichletTransform
