-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquare_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:58.059368+00:00
-- url     : https://prove2.me/submissions/0e568537-3549-4304-b417-f08ab2b6b2c9

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_a9.hex_13.Thm_SYK_GaussianChaos_hermite_two_eval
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
    (∫ x, centeredGaussianSquare x ∂gaussianReal 0 1) = 0 := by
  have h := hermite_pair_integral_real 2 0
  simp only [if_neg (by decide : 2 ≠ 0)] at h
  simp only [Polynomial.hermite_zero, map_one, mul_one,
    hermite_two_eval] at h
  unfold centeredGaussianSquare
  rw [integral_div, h, zero_div]
end SYK.CLT
