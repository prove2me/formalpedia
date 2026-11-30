-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_three_deriv_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:21.71744+00:00
-- url     : https://prove2.me/submissions/74acbc79-00d0-4193-a178-b65a197f6cbc

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_5c.hex_d5.Thm_Auto_aux_intervalDifferenceQuotient_lipschitz
public import Theorems.hex_6a.hex_34.Thm_Auto_aux_standardBumpFiniteDensity_two_lipschitz
public import Theorems.hex_14.hex_ce.Thm_Auto_aux_standardBumpFiniteDensity_three_deriv_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x y : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 3) x -
      deriv (aux_standardBumpFiniteDensity 3) y| ≤ 256 * |x - y| := by
  rw [aux_standardBumpFiniteDensity_three_deriv_eq,
    aux_standardBumpFiniteDensity_three_deriv_eq]
  have h := aux_intervalDifferenceQuotient_lipschitz
    (aux_standardBumpFiniteDensity 2) 8 (aux_standardBumpRadius 2) x y
    (aux_standardBumpRadius_pos _) aux_standardBumpFiniteDensity_two_lipschitz
  norm_num [aux_standardBumpRadius] at h ⊢
  exact h
end Auto
