-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:07.938129+00:00
-- url     : https://prove2.me/submissions/c8d461fc-6805-4caf-a91d-c1b2ac480da9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8d.hex_16.Thm_Auto_aux_gaussian_hasDerivAt
public import Theorems.hex_06.hex_58.Thm_Auto_gaussianBumpDecay
public import Theorems.hex_d7.hex_39.Thm_Auto_gaussianRescale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (s x : ℝ) (hs : 0 < s) (N : ℕ) :
    |deriv (gaussianRescale s) x| ≤
      s⁻¹ * C_gaussianBumpDecay 1 N * scaledBracketBump N s x := by
  rw [(gaussianRescale_hasDerivAt s x).deriv]
  have hbase := gaussianBumpDecay (s⁻¹ * x) 1 N
  rw [iteratedDeriv_one] at hbase
  rw [(aux_gaussian_hasDerivAt (s⁻¹ * x)).deriv] at hbase
  have hinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  calc
    |s⁻¹ * (-2 * Real.pi * (s⁻¹ * x) * Auto.gaussian (s⁻¹ * x)) * s⁻¹| =
        s⁻¹ * |-2 * Real.pi * (s⁻¹ * x) * Auto.gaussian (s⁻¹ * x)| * s⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hinv]
    _ ≤ s⁻¹ * (C_gaussianBumpDecay 1 N * bracketBump (s⁻¹ * x) ^ N) * s⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hinv) hinv
    _ = s⁻¹ * C_gaussianBumpDecay 1 N * scaledBracketBump N s x := by
      unfold scaledBracketBump bracketBump
      ring
end Auto
