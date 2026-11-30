-- Prove2me | solution 1 for DirichletTransform.dirichletChartDensity_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:08:11.967723+00:00
-- url     : https://prove2.me/submissions/94657b17-a8ae-49ed-bdea-8a7ae003c4c1

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Theorems.hex_4a.hex_c3.Thm_DirichletTransform_prod_positiveGammaPower_eq_regDirichletDensity

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (b : ι → ℂ)
    (x : {j : ι // j ≠ i} → ℝ) :
    dirichletChartDensity i b x = regDirichletDensity b (stdSimplexCoordMap i x) :=
  prod_positiveGammaPower_eq_regDirichletDensity b _ (sum_stdSimplexCoordMap i x)
end DirichletTransform
