-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_frequency_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:23.817129+00:00
-- url     : https://prove2.me/submissions/790904b7-b2a5-48b9-86b5-809ff9d4c930

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9c.hex_7f.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussian_half
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ r ξ : ℝ}
    (hrsq : r ^ 2 = t₁ ^ 2 - t₀ ^ 2) :
    Real.sqrt (Auto.gaussian (t₀ * ξ) - Auto.gaussian (t₁ * ξ)) =
      Auto.gaussian ((t₀ * (Real.sqrt 2)⁻¹) * ξ) *
        Real.sqrt (1 - Auto.gaussian (r * ξ)) := by
  have hprod : Auto.gaussian (t₀ * ξ) * Auto.gaussian (r * ξ) =
      Auto.gaussian (t₁ * ξ) := by
    have ht : t₁ ^ 2 = t₀ ^ 2 + r ^ 2 := by linarith
    have hsq : (t₁ * ξ) ^ 2 = (t₀ * ξ) ^ 2 + (r * ξ) ^ 2 := by
      calc
        (t₁ * ξ) ^ 2 = t₁ ^ 2 * ξ ^ 2 := by ring
        _ = (t₀ ^ 2 + r ^ 2) * ξ ^ 2 := by rw [ht]
        _ = (t₀ * ξ) ^ 2 + (r * ξ) ^ 2 := by ring
    unfold Auto.gaussian
    rw [← Real.exp_add]
    congr 1
    rw [hsq]
    ring
  rw [← hprod]
  have hfactor : Auto.gaussian (t₀ * ξ) -
      Auto.gaussian (t₀ * ξ) * Auto.gaussian (r * ξ) =
      Auto.gaussian (t₀ * ξ) * (1 - Auto.gaussian (r * ξ)) := by ring
  rw [hfactor]
  rw [Real.sqrt_mul (aux_gaussian_pos _).le]
  congr 1
  convert aux_diagonalSquareRoot_sqrtGaussian_half (t₀ * ξ) using 1; ring_nf
end Auto
