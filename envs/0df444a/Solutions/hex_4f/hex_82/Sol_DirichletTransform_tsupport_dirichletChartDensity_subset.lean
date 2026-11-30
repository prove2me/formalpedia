-- Prove2me | solution 1 for DirichletTransform.tsupport_dirichletChartDensity_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:15:31.534392+00:00
-- url     : https://prove2.me/submissions/b312c3dc-ce99-47d2-b59a-1437bff9fc72

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Theorems.hex_ae.hex_15.Thm_DirichletTransform_dirichletChartDensity_eq

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (b : ι → ℂ) :
    tsupport (dirichletChartDensity i b) ⊆
      stdSimplexCoordMap i ⁻¹' Convexity.StdSimplex.coordinateSet ℝ ι := by
  apply closure_minimal ?_ ((Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).preimage
    (continuous_stdSimplexCoordMap i))
  intro x hx
  by_contra hn
  apply hx
  rw [dirichletChartDensity_eq, regDirichletDensity, Set.indicator_of_notMem]
  exact fun h => hn h.1
end DirichletTransform
