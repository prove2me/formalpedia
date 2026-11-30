-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_three_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:13:01.188551+00:00
-- url     : https://prove2.me/submissions/265ec2b7-f936-4189-9707-eb03d0a428c1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_0a.hex_0a.Thm_Auto_aux_intervalDifferenceQuotient_le_of_lipschitz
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
theorem _root_.solution (x : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 3) x| ≤ 8 := by
  rw [aux_standardBumpFiniteDensity_three_deriv_eq]
  exact aux_intervalDifferenceQuotient_le_of_lipschitz
    (aux_standardBumpFiniteDensity 2) 8 (aux_standardBumpRadius 2) x
    (aux_standardBumpRadius_pos _) aux_standardBumpFiniteDensity_two_lipschitz
end Auto
