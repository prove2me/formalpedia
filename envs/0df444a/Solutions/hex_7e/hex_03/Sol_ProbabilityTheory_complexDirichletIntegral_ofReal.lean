-- Prove2me | solution 1 for ProbabilityTheory.complexDirichletIntegral_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:59:22.16114+00:00
-- url     : https://prove2.me/submissions/f3d07289-c6a3-4fd9-8b8c-8abf30be7841

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Theorems.hex_0c.hex_3d.Thm_ProbabilityTheory_complexDirichletDensity_ofReal
public import Theorems.hex_70.hex_e5.Thm_DirichletTransform_integral_dirichletMeasure_complex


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
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℂ) :
    complexDirichletIntegral (fun i ↦ (b i : ℂ)) f = ∫ u, f u ∂dirichletMeasure b := by
  rw [DirichletTransform.integral_dirichletMeasure_complex hb]
  unfold complexDirichletIntegral
  apply integral_congr_ae
  filter_upwards with u
  rw [complexDirichletDensity_ofReal hb]
end ProbabilityTheory
