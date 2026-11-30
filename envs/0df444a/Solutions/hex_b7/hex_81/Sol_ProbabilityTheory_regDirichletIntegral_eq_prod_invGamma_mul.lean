-- Prove2me | solution 1 for ProbabilityTheory.regDirichletIntegral_eq_prod_invGamma_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:25:36.603344+00:00
-- url     : https://prove2.me/submissions/9e012e9c-d2ad-4dc8-be0c-bc506f0ffcb2

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Theorems.hex_dc.hex_03.Thm_ProbabilityTheory_ae_mem_stdSimplexInterior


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
theorem _root_.solution
    (b : ι → ℂ) (f : (ι → ℝ) → ℂ) :
    regDirichletIntegral b f =
      (∏ i, (Gamma (b i))⁻¹) *
        ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (∏ i, (u i : ℂ) ^ (b i - 1)) * f u
          ∂stdSimplexMeasure := by
  classical
  unfold regDirichletIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_mem_stdSimplexInterior (ι := ι)] with u hinter
  rw [regDirichletDensity, Set.indicator_of_mem hinter]
  rw [Finset.prod_div_distrib, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  ring
end ProbabilityTheory
