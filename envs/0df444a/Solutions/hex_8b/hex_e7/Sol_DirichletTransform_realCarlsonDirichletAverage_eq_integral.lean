-- Prove2me | solution 1 for DirichletTransform.realCarlsonDirichletAverage_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:10.983662+00:00
-- url     : https://prove2.me/submissions/01e032d0-7722-4ff2-8df3-5829aea48c07

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Theorems.hex_70.hex_e5.Thm_DirichletTransform_integral_dirichletMeasure_complex


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (z : ι → ℂ) (f : ℂ → ℂ) :
    realCarlsonDirichletAverage b z f =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι,
        (dirichletPdfReal b u : ℂ) * f (carlsonAffineForm z u)
          ∂stdSimplexMeasure :=
  integral_dirichletMeasure_complex hb _
end DirichletTransform
