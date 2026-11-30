-- Prove2me | solution 1 for ProbabilityTheory.complexDirichletIntegral_ofReal_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:07.911713+00:00
-- url     : https://prove2.me/submissions/f280ec97-2ca3-46d6-bd32-ff2b1b178d25

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Theorems.hex_7e.hex_03.Thm_ProbabilityTheory_complexDirichletIntegral_ofReal

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℝ) :
    complexDirichletIntegral (fun i ↦ (b i : ℂ)) (fun u ↦ (f u : ℂ)) =
      ((∫ u, f u ∂dirichletMeasure b) : ℂ) := by
  rw [complexDirichletIntegral_ofReal hb, integral_complex_ofReal]
end ProbabilityTheory
