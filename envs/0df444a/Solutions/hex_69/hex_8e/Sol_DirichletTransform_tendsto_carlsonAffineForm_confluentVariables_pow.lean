-- Prove2me | solution 1 for DirichletTransform.tendsto_carlsonAffineForm_confluentVariables_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:21:49.287267+00:00
-- url     : https://prove2.me/submissions/9e46ca5e-f059-479e-b711-8ffc43920b80

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Theorems.hex_dc.hex_3b.Thm_DirichletTransform_carlsonAffineForm_confluentVariables

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    Tendsto (fun n : ℕ ↦ carlsonAffineForm (carlsonConfluentVariables n z) u ^ n)
      atTop (𝓝 (exp (carlsonAffineForm z u))) := by
  apply (Complex.tendsto_one_add_div_pow_exp (carlsonAffineForm z u)).congr'
  filter_upwards with n
  rw [carlsonAffineForm_confluentVariables hu]
end DirichletTransform
