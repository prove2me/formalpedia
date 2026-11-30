-- Prove2me | solution 1 for DirichletTransform.hasLineDerivAt_dirichletChartDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:15:40.715938+00:00
-- url     : https://prove2.me/submissions/b7a24ea7-8ad6-48a2-bd06-c234172936e8

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Theorems.hex_bc.hex_aa.Thm_DirichletTransform_dirichletChartDensity_lower
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_d1.hex_cb.Thm_DirichletTransform_hasDerivAt_positiveGammaPower
public import Theorems.hex_d5.hex_61.Thm_DirichletTransform_stdSimplexCoordMap_add_single
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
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
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (j : {j : ι // j ≠ i})
    (b : ι → ℂ) (hb : ∀ k, 2 < (b k).re) (x : {j : ι // j ≠ i} → ℝ) :
    HasLineDerivAt ℝ (dirichletChartDensity i b)
      (dirichletChartDensity i (b - Pi.single (j : ι) 1) x -
        dirichletChartDensity i (b - Pi.single i 1) x) x (Pi.single j 1) := by
  let v : ι → ℝ := Pi.single (j : ι) 1 - Pi.single i 1
  have h (k : ι) : HasDerivAt
      (fun t : ℝ => positiveGammaPower (b k) (stdSimplexCoordMap i x k + t * v k))
      (v k • positiveGammaPower (b k - 1) (stdSimplexCoordMap i x k)) 0 := by
    simpa using! (hasDerivAt_positiveGammaPower (hb k) (stdSimplexCoordMap i x k)).scomp_of_eq 0
      ((hasDerivAt_const 0 (stdSimplexCoordMap i x k)).add
        ((hasDerivAt_id 0).mul_const (v k))) (by simp)
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun k _ => h k)
  have hd : (∑ k : ι,
      (∏ l ∈ Finset.univ.erase k, positiveGammaPower (b l) (stdSimplexCoordMap i x l)) •
        (v k • positiveGammaPower (b k - 1) (stdSimplexCoordMap i x k))) =
      dirichletChartDensity i (b - Pi.single (j : ι) 1) x -
        dirichletChartDensity i (b - Pi.single i 1) x := by
    simp only [smul_eq_mul, Complex.real_smul]
    have heq (k : ι) :
        (∏ l ∈ Finset.univ.erase k, positiveGammaPower (b l) (stdSimplexCoordMap i x l)) *
          ((v k : ℂ) * positiveGammaPower (b k - 1) (stdSimplexCoordMap i x k)) =
        (v k : ℂ) * dirichletChartDensity i (b - Pi.single k 1) x := by
      rw [dirichletChartDensity_lower]; ring
    simp_rw [heq]
    simp [v, Pi.single_apply, sub_mul, Finset.sum_sub_distrib,
      apply_ite Complex.ofReal, ite_mul]
  change HasDerivAt (fun t : ℝ => dirichletChartDensity i b (x + t • Pi.single j 1)) _ 0
  simp_rw [dirichletChartDensity, stdSimplexCoordMap_add_single]
  convert! hp using 1
  simpa [dirichletChartDensity] using hd.symm
end DirichletTransform
