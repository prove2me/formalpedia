-- Prove2me | solution 1 for Noba2021.Bridges.convolutionExponentialMomentProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:29.783516+00:00
-- url     : https://prove2.me/submissions/2005fbad-bbc0-4ac2-b908-bec3d8ec232c

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (θ : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂(μ ∗ ν)) =
      (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂μ)*
      (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂ν) := by
  let f (z : ℝ) := ENNReal.ofReal (Real.exp (θ*z))
  have hf : Measurable f := by unfold f; fun_prop
  let A (p : ℝ × ℝ) := p.1+p.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  change (∫⁻ z, f z ∂Measure.map A (μ.prod ν))=_
  rw [lintegral_map hf hA]
  have hE (p : ℝ × ℝ) : f (A p)=f p.1*f p.2 := by
    unfold A f
    rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hE]
  exact lintegral_prod_mul hf.aemeasurable hf.aemeasurable
