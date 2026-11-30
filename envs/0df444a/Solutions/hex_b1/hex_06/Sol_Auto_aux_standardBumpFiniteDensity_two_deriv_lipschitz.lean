-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_two_deriv_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:07:52.511509+00:00
-- url     : https://prove2.me/submissions/a43b335b-b283-472a-9c20-f065e7aad9e3

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_5c.hex_d5.Thm_Auto_aux_intervalDifferenceQuotient_lipschitz
public import Theorems.hex_f0.hex_6a.Thm_Auto_aux_standardBumpFiniteDensity_one_lipschitz
public import Theorems.hex_cc.hex_46.Thm_Auto_aux_standardBumpFiniteDensity_two_deriv_eq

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
    |deriv (aux_standardBumpFiniteDensity 2) x -
      deriv (aux_standardBumpFiniteDensity 2) y| ≤ 128 * |x - y| := by
  rw [aux_standardBumpFiniteDensity_two_deriv_eq,
    aux_standardBumpFiniteDensity_two_deriv_eq]
  have h := aux_intervalDifferenceQuotient_lipschitz
    (aux_standardBumpFiniteDensity 1) 8 (aux_standardBumpRadius 1) x y
    (aux_standardBumpRadius_pos _) aux_standardBumpFiniteDensity_one_lipschitz
  norm_num [aux_standardBumpRadius] at h ⊢
  exact h
end Auto
