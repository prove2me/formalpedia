-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonTaylorSeries_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:13:51.872778+00:00
-- url     : https://prove2.me/submissions/2a3b6694-99b8-4067-9208-3a3ff6212b73

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Theorems.hex_d1.hex_ba.Thm_DirichletTransform_hasSumLocallyUniformlyOn_regCarlsonTaylorSeries_joint
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi
public import Theorems.hex_86.hex_c2.Thm_DirichletTransform_analyticAt_regCarlsonR_comp
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R)) :
    AnalyticOnNhd ℂ
      (fun p : Sum ι ι → ℂ => regCarlsonTaylorSeries A
        (fun n => iteratedDeriv n f A / n.factorial)
        (fun i => p (.inr i)) (fun i => p (.inl i)))
      {p : Sum ι ι → ℂ | ‖fun i => p (.inr i) - A‖ < R} := by
  apply (hasSumLocallyUniformlyOn_regCarlsonTaylorSeries_joint hf).analyticOnNhd_pi
  · intro n p _
    exact analyticAt_const.mul (analyticAt_regCarlsonR_comp
      (b := fun p : Sum ι ι → ℂ => fun i => p (.inl i))
      (z := fun p : Sum ι ι → ℂ => fun i => p (.inr i) - A) (x := p)
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (.inl i)).analyticAt p)
      (fun i => ((ContinuousLinearMap.proj (R := ℂ) (.inr i)).analyticAt p).sub analyticAt_const) n)
  · apply isOpen_lt _ continuous_const
    fun_prop
end DirichletTransform
