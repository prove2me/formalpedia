-- Prove2me | solution 1 for differentiableOn_iff_analyticOnNhd_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:34:13.84098+00:00
-- url     : https://prove2.me/submissions/baadec9b-4a03-49b4-8e26-d4ccac2271a3

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi

set_option autoImplicit true
@[expose] public section
public section
open Set
open scoped Classical
variable {ι F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hU : IsOpen U) : DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U :=
  ⟨fun hf ↦ hf.analyticOnNhd_pi hU, fun hf ↦ hf.differentiableOn⟩
