-- Prove2me | solution 1 for DirichletTransform.integrableOn_regDirichletDensity_mul_carlsonTKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:08.85203+00:00
-- url     : https://prove2.me/submissions/c408d7ef-964b-4567-a823-35c36a6b67cd

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_d3.hex_8e.Thm_DirichletTransform_continuousOn_carlsonTKernel_carlsonAffineForm
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonTVariableDomain) :
    IntegrableOn (fun u : ι → ℝ =>
      regDirichletDensity b u * carlsonTKernel (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) MeasureTheory.Measure.stdSimplexMeasure :=
  integrableOn_regDirichletDensity_mul b hb
    (continuousOn_carlsonTKernel_carlsonAffineForm hz)
end DirichletTransform
