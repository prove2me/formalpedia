-- Prove2me | solution 1 for Differentiable.analyticOnNhd_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:37.130504+00:00
-- url     : https://prove2.me/submissions/a2a1034d-1546-4f39-9b86-ad6e38f3866a

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Theorems.hex_24.hex_90.Thm_DifferentiableOn_analyticOnNhd_finiteDimensional

set_option autoImplicit true
@[expose] public section
public section
open Set
open scoped Classical
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
namespace Differentiable
theorem _root_.solution {f : E → F}
    (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  hf.differentiableOn.analyticOnNhd_finiteDimensional isOpen_univ
end Differentiable
