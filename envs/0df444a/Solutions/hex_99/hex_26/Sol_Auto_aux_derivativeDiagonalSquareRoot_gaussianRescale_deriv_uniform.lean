-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:56.971514+00:00
-- url     : https://prove2.me/submissions/2947c4b3-ce30-4e5d-9b5f-65938a0c8445

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_84.hex_1b.Thm_Auto_gaussianRescale_deriv_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t x : ℝ}
    (ht : 1 ≤ t) :
    |deriv (gaussianRescale t) x| ≤ C_gaussianBumpDecay 1 2 := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hinv : t⁻¹ ≤ 1 := (inv_le_one₀ htpos).mpr ht
  have hsbb : scaledBracketBump 2 t x ≤ t⁻¹ :=
    aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv htpos
  have hleft : 0 ≤ t⁻¹ * C_gaussianBumpDecay 1 2 :=
    mul_nonneg (inv_nonneg.mpr htpos.le)
      (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
  calc
    |deriv (gaussianRescale t) x| ≤
        t⁻¹ * C_gaussianBumpDecay 1 2 * scaledBracketBump 2 t x :=
      gaussianRescale_deriv_bound htpos
    _ = (t⁻¹ * C_gaussianBumpDecay 1 2) * scaledBracketBump 2 t x := by ring
    _ ≤ (t⁻¹ * C_gaussianBumpDecay 1 2) * t⁻¹ :=
      mul_le_mul_of_nonneg_left hsbb hleft
    _ = t⁻¹ * C_gaussianBumpDecay 1 2 * t⁻¹ := by ring
    _ = C_gaussianBumpDecay 1 2 * (t⁻¹ * t⁻¹) := by ring
    _ ≤ C_gaussianBumpDecay 1 2 * 1 :=
      mul_le_mul_of_nonneg_left
        (mul_le_one₀ hinv (inv_nonneg.mpr htpos.le) hinv)
        (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
    _ = C_gaussianBumpDecay 1 2 := by ring
end Auto
