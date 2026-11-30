-- Prove2me | solution 1 for DirichletTransform.TwoVariable.FirstQuadraticDomain.affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:42:46.615082+00:00
-- url     : https://prove2.me/submissions/20f42801-bd78-43ef-b78f-3dc83d71f779

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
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
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private lemma re_affine_prod_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re)
    (hxy : 0 < (x * y).re) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (((1 - s : ℂ) + s * x) * ((1 - s : ℂ) + s * y)).re := by
  have heq : (((1 - s : ℂ) + s * x) * ((1 - s : ℂ) + s * y)).re =
      (1 - s) ^ 2 + s * (1 - s) * (x.re + y.re) + s ^ 2 * (x * y).re := by
    simp [mul_re, sub_re, add_re]
    ring
  rw [heq]
  have hmiddle : 0 ≤ s * (1 - s) * (x.re + y.re) := by positivity
  by_cases hs : s = 1
  · subst s; simpa using hxy
  · have : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne hs1 hs))
    positivity
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
namespace FirstQuadraticDomain
theorem _root_.solution {x y : ℂ} (hz : FirstQuadraticDomain x y)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    FirstQuadraticDomain (1 - (r : ℂ) + r * x) (1 - (r : ℂ) + r * y) := by
  have hpos {v : ℂ} (hv : 0 < v.re) : 0 < (1 - (r : ℂ) + r * v).re := by
    have H := convex_carlsonRightHalfPlane (by norm_num [carlsonRightHalfPlane] : (1 : ℂ) ∈ carlsonRightHalfPlane)
      hv (sub_nonneg.mpr hr.2) hr.1 (by ring : 1 - r + r = 1)
    simpa [Complex.real_smul, carlsonRightHalfPlane] using H
  have hm : 0 < ((x + y) / 2).re := by
    have hx := hz.1 0
    have hy := hz.1 1
    change 0 < x.re at hx
    change 0 < y.re at hy
    simp only [div_ofNat_re, add_re]
    positivity
  have hA := re_affine_prod_pos hm hm (by
    have hh := hz.2 0
    change 0 < (((x + y) / 2) ^ 2).re at hh
    simpa only [pow_two] using hh) hr.1 hr.2
  have heq : arithmeticMeanSq ((1 - (r : ℂ) + r * x)) ((1 - (r : ℂ) + r * y)) =
      (1 - (r : ℂ) + r * ((x + y) / 2)) *
        (1 - (r : ℂ) + r * ((x + y) / 2)) := by
    dsimp [arithmeticMeanSq]; ring
  constructor
  · intro i; fin_cases i
    · exact hpos (hz.1 0)
    · exact hpos (hz.1 1)
  · intro i; fin_cases i
    · change 0 < (arithmeticMeanSq _ _).re
      rw [heq]
      exact hA
    · exact re_affine_prod_pos (hz.1 0) (hz.1 1) (hz.2 1) hr.1 hr.2
end FirstQuadraticDomain
end DirichletTransform.TwoVariable
