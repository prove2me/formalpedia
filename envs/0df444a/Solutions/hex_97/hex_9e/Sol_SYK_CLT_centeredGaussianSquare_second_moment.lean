-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquare_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:59.649343+00:00
-- url     : https://prove2.me/submissions/e48b8158-15e7-444b-b83c-a9b2c4094eaf

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution :
    (∫ x, centeredGaussianSquare x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := hermite_pair_integral_real 2 2
  norm_num at h
  have heq : (fun x : ℝ => centeredGaussianSquare x ^ 2) =
      fun x => ((x ^ 2 - 1) * (x ^ 2 - 1)) / 2 := by
    funext x
    unfold centeredGaussianSquare
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h' : (∫ x : ℝ, (x ^ 2 - 1) * (x ^ 2 - 1) ∂gaussianReal 0 1) = 2 := by
    simpa only [pow_two] using h
  rw [heq, integral_div, h']
  norm_num
end SYK.CLT
