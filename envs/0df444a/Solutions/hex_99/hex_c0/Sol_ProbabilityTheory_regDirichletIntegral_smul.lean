-- Prove2me | solution 1 for ProbabilityTheory.regDirichletIntegral_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:58.769974+00:00
-- url     : https://prove2.me/submissions/af4f7579-cec6-4eef-966c-75b8fb1bf892

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex

set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution (b : ι → ℂ) (f : (ι → ℝ) → ℂ) (c : ℂ)
    : regDirichletIntegral b (fun u => c * f u) =
    c * regDirichletIntegral b f := by
  unfold regDirichletIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  ring
end ProbabilityTheory
