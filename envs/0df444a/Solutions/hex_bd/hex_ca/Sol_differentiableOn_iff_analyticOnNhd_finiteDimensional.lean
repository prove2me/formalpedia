-- Prove2me | solution 1 for differentiableOn_iff_analyticOnNhd_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:34:25.789658+00:00
-- url     : https://prove2.me/submissions/2c54a093-fe25-48f7-b935-b73427f8abdc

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
theorem _root_.solution {U : Set E} {f : E → F}
    (hU : IsOpen U) : DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U :=
  ⟨fun hf => hf.analyticOnNhd_finiteDimensional hU, fun hf => hf.differentiableOn⟩
