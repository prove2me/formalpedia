-- Prove2me | solution 1 for ProbabilityTheory.dirichletMeasureUniform_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:54.054048+00:00
-- url     : https://prove2.me/submissions/44cde653-9b48-41d0-b260-3ddb39f0ecdc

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
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict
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
theorem _root_.solution :
    dirichletMeasureUniform (ι := ι) 1 =
      (1 / stdSimplexMeasure (Convexity.StdSimplex.coordinateSet ℝ ι)) •
      stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι) := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let : IsEmpty ι := hι
      simp [dirichletMeasureUniform, dirichletMeasure, stdSimplexMeasure_empty]
  | inr hι =>
      let : Nonempty ι := hι
      let b : ι → ℝ := fun _ => 1
      have hb : b ∈ mvRealBetaDomain := by simp [b, mvRealBetaDomain]
      have hs := (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
      rw [show dirichletMeasureUniform (ι := ι) 1 = dirichletMeasure b by rfl]
      rw [← dirichletMeasure_restrict b]
      unfold dirichletMeasure
      rw [restrict_withDensity hs]
      have hd : dirichletPdf b =ᵐ[stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι)]
          fun _ => ENNReal.ofReal (1 / mvRealBeta b) := by
        have hmem := self_mem_ae_restrict (μ := stdSimplexMeasure) hs
        have hpos := ae_zero_lt_of_mem_stdSimplex (ι := ι)
        filter_upwards [hmem, hpos] with u hu hupos
        simp [dirichletPdf, dirichletPdfReal, stdSimplexInterior, hu, hupos, b]
      rw [withDensity_congr_ae hd, withDensity_const]
      congr 1
      rw [stdSimplexMeasure_stdSimplex]
      unfold mvRealBeta
      have hcpos : 0 < Fintype.card ι := Fintype.card_pos
      have hgamma : 0 < Gamma (Fintype.card ι : ℝ) :=
        Gamma_pos_of_pos (by exact_mod_cast hcpos)
      simp only [b, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Gamma_one]
      have hcard : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
      rw [show (Fintype.card ι : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 by
        exact_mod_cast hcard]
      rw [Gamma_nat_eq_factorial]
      simp
end ProbabilityTheory
