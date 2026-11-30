-- Prove2me | solution 1 for ProbabilityTheory.dirichletMeasure_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:31:03.463038+00:00
-- url     : https://prove2.me/submissions/ec8ca4f2-6941-4f4e-b0a0-3624825b610d

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Theorems.hex_5b.hex_d3.Thm_ProbabilityTheory_dirichletPdfReal_nonneg
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_47.hex_7f.Thm_ProbabilityTheory_integrableOn_mvRealBetaMonomial
public import Theorems.hex_e9.hex_93.Thm_ProbabilityTheory_mvRealBeta_eq_integral
public import Theorems.hex_e0.hex_e6.Thm_ProbabilityTheory_mvRealBeta_pos
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution
    [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    dirichletMeasure b (Convexity.StdSimplex.coordinateSet ℝ ι) = 1 := by
  let p : (ι → ℝ) → ℝ := fun u => ∏ i, u i ^ (b i - 1)
  have hp_int : IntegrableOn p (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure :=
    integrableOn_mvRealBetaMonomial hb
  have hd_int : IntegrableOn (dirichletPdfReal b) (Convexity.StdSimplex.coordinateSet ℝ ι)
      stdSimplexMeasure := by
    apply hp_int.const_mul (1 / mvRealBeta b) |>.congr
    have hae := ae_zero_lt_of_mem_stdSimplex (ι := ι)
    have hmem := self_mem_ae_restrict
      (μ := stdSimplexMeasure) (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
    filter_upwards [hmem, hae] with u hu hpos
    simp [dirichletPdfReal, stdSimplexInterior, hu, hpos, p]
  have hd_integral :
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, dirichletPdfReal b u ∂stdSimplexMeasure = 1 := by
    have hae := ae_zero_lt_of_mem_stdSimplex (ι := ι)
    have hmem := self_mem_ae_restrict
      (μ := stdSimplexMeasure) (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
    calc
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, dirichletPdfReal b u ∂stdSimplexMeasure =
          ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (1 / mvRealBeta b) * p u ∂stdSimplexMeasure := by
            apply integral_congr_ae
            filter_upwards [hmem, hae] with u hu hpos
            simp [dirichletPdfReal, stdSimplexInterior, hu, hpos, p]
      _ = (1 / mvRealBeta b) * ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, p u ∂stdSimplexMeasure := by
        rw [MeasureTheory.integral_const_mul]
      _ = 1 := by
        rw [← mvRealBeta_eq_integral hb]
        field_simp [ne_of_gt (mvRealBeta_pos hb)]
  unfold dirichletMeasure
  rw [withDensity_apply _ (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet]
  unfold dirichletPdf
  rw [← ofReal_integral_eq_lintegral_ofReal hd_int]
  · rw [hd_integral]
    simp
  · filter_upwards with u
    exact dirichletPdfReal_nonneg hb u
end ProbabilityTheory
