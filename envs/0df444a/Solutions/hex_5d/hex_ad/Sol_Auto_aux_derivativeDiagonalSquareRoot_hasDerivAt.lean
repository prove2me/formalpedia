-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:04:19.292756+00:00
-- url     : https://prove2.me/submissions/6d42a98d-02e1-4853-8eec-e936bae82ffe

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_57.hex_09.Thm_Auto_aux_diagonalSquareRoot_representation
public import Theorems.hex_61.hex_60.Thm_Auto_aux_diagonalScaleGeometry
public import Theorems.hex_13.hex_15.Thm_Auto_aux_derivativeDiagonalSquareRoot_convolution_flip
public import Theorems.hex_c8.hex_b6.Thm_Auto_aux_derivativeDiagonalSquareRoot_convolution_hasDerivAt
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
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    HasDerivAt (diagonalSquareRoot t₀ t₁)
      (deriv (gaussianRescale (t₀ * (Real.sqrt 2)⁻¹)) x -
        ∫ y : ℝ, gaussianRescale (t₀ * (Real.sqrt 2)⁻¹) y *
          deriv (aux_diagonalSquareRoot_rhoScale (Real.sqrt (t₁ ^ 2 - t₀ ^ 2))) (x - y)) x := by
  let sigma : ℝ := t₀ * (Real.sqrt 2)⁻¹
  let r : ℝ := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
  obtain ⟨hsigma, _hsigma_r, _hr_le, _ht₀_sigma, _ht₁_r⟩ :=
    aux_diagonalScaleGeometry ht hscale
  have hr : 0 < r := by
    dsimp [r]
    apply Real.sqrt_pos.2
    calc
      t₁ ^ 2 - t₀ ^ 2 = (t₁ - t₀) * (t₁ + t₀) := by ring
      _ > 0 := mul_pos (by linarith) (by linarith)
  obtain ⟨_hconvInt, hconv⟩ :=
    aux_derivativeDiagonalSquareRoot_convolution_hasDerivAt sigma r x hsigma hr
  have hgauss : HasDerivAt (gaussianRescale sigma)
      (deriv (gaussianRescale sigma) x) x := by
    rw [(gaussianRescale_hasDerivAt sigma x).deriv]
    exact gaussianRescale_hasDerivAt sigma x
  have hrepresentation : diagonalSquareRoot t₀ t₁ = fun z : ℝ =>
      gaussianRescale sigma z - ∫ y : ℝ, gaussianRescale sigma y *
        aux_diagonalSquareRoot_rhoScale r (z - y) := by
    funext z
    dsimp [sigma, r]
    rw [aux_diagonalSquareRoot_representation ht hscale z,
      aux_derivativeDiagonalSquareRoot_convolution_flip]
  rw [hrepresentation]
  exact hgauss.sub hconv
end Auto
