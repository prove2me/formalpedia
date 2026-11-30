-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_gaussianRescale_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:51.515566+00:00
-- url     : https://prove2.me/submissions/91fd5f2e-61b8-4b6c-acaa-9da035182e10

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_06.hex_58.Thm_Auto_gaussianBumpDecay


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (s x : ℝ) (hs : 0 < s) (N : ℕ) :
    |gaussianRescale s x| ≤ C_gaussianBumpDecay 0 N * scaledBracketBump N s x := by
  have h := gaussianBumpDecay (s⁻¹ * x) 0 N
  rw [iteratedDeriv_zero] at h
  rw [abs_of_pos (aux_gaussian_pos _)] at h
  unfold gaussianRescale scaledBracketBump
  simp only [bracketBump] at h
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le),
    abs_of_nonneg (aux_gaussian_pos _).le]
  calc
    s⁻¹ * Auto.gaussian (s⁻¹ * x) ≤
        s⁻¹ * (C_gaussianBumpDecay 0 N * ((1 + |s⁻¹ * x|)⁻¹) ^ N) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)
    _ = C_gaussianBumpDecay 0 N * (s⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ N) := by
      ac_rfl
end Auto
