-- Prove2me | solution 1 for DirichletTransform.integrable_dirichletChartDensity_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:22:13.651248+00:00
-- url     : https://prove2.me/submissions/4ac6b736-8e60-4f88-8b45-3ce5111aa016

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Theorems.hex_66.hex_fa.Thm_DirichletTransform_dirichletChartDensity_mul_eq_indicator
public import Theorems.hex_f6.hex_03.Thm_DirichletTransform_isClosed_stdSimplexFreeCoords
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_43.hex_7e.Thm_isClosedEmbedding_stdSimplexCoordMap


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
    (hb : b ∈ mvBetaConvergent) {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    Integrable (fun x => dirichletChartDensity i b x * f (stdSimplexCoordMap i x)) := by
  let : Nonempty ι := ⟨i⟩
  have h := integrableOn_regDirichletDensity_mul b hb hf
  rw [IntegrableOn, Measure.stdSimplexMeasure_restrict_stdSimplex i] at h
  have h' := (isClosedEmbedding_stdSimplexCoordMap i).measurableEmbedding.integrable_map_iff.mp h
  rw [dirichletChartDensity_mul_eq_indicator,
    integrable_indicator_iff (isClosed_stdSimplexFreeCoords i).measurableSet]
  exact h'
end DirichletTransform
