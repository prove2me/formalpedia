-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_gaussianDifference_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:13:22.659162+00:00
-- url     : https://prove2.me/submissions/2459818d-67a9-4c11-a2d4-7fc06228903c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5f.hex_fb.Thm_Auto_aux_gaussianBumpDecomposition_gaussian_rpow
public import Theorems.hex_92.hex_56.Thm_Auto_aux_gaussianBumpDecomposition_gaussian_split
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_af.hex_b8.Thm_Auto_aux_one_sub_gaussian_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {a b nu x : ℝ}
    (h : 0 ≤ b ^ 2 - a ^ 2) (hnu : nu ≤ 0) :
    (Auto.gaussian (a * x) - Auto.gaussian (b * x)) ^ nu =
      (Auto.gaussian (a * Real.sqrt |nu| * x))⁻¹ *
        (1 - Auto.gaussian (Real.sqrt (b ^ 2 - a ^ 2) * x)) ^ nu := by
  have hsplit : Auto.gaussian (a * x) - Auto.gaussian (b * x) =
      Auto.gaussian (a * x) *
        (1 - Auto.gaussian (Real.sqrt (b ^ 2 - a ^ 2) * x)) := by
    rw [aux_gaussianBumpDecomposition_gaussian_split h]
    ring
  have hnu' : nu = -|nu| := by
    rw [abs_of_nonpos hnu]
    ring
  have hpow : Auto.gaussian (a * x) ^ nu =
      (Auto.gaussian (a * Real.sqrt |nu| * x))⁻¹ := by
    calc
      Auto.gaussian (a * x) ^ nu = Auto.gaussian (a * x) ^ (-|nu|) := by
        conv_lhs => rw [hnu']
      _ = (Auto.gaussian (a * x) ^ |nu|)⁻¹ :=
        Real.rpow_neg (aux_gaussian_pos _).le _
      _ = (Auto.gaussian (a * Real.sqrt |nu| * x))⁻¹ := by
        rw [aux_gaussianBumpDecomposition_gaussian_rpow a |nu| x (abs_nonneg nu)]
  rw [hsplit, Real.mul_rpow (aux_gaussian_pos _).le
    (aux_one_sub_gaussian_nonneg _)]
  rw [hpow]
end Auto
