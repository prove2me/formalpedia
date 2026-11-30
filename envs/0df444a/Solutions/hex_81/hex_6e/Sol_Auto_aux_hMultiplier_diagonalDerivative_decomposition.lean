-- Prove2me | solution 1 for Auto.aux_hMultiplier_diagonalDerivative_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:26.057272+00:00
-- url     : https://prove2.me/submissions/ff7c8782-9cf5-4087-af07-27dba67beb34

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_e1.Thm_Auto_aux_diagonalDerivative_tensor
public import Theorems.hex_9f.hex_e9.Thm_Auto_aux_diagonalDerivative_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (hs₀ : DifferentiableAt ℝ (sMultiplier γ i j) v.1)
    (hs₁ : DifferentiableAt ℝ (sMultiplier γ i j) v.2)
    (htensor : DifferentiableAt ℝ (fun t : ℝ =>
      sMultiplier γ i j (v.1 + t) * sMultiplier γ i j (v.2 + t)) 0)
    (hprev : DifferentiableAt ℝ (fun t : ℝ =>
      gammaGaussian γ i (j - 1) (v.1 + t, v.2 + t)) 0)
    (hcurr : DifferentiableAt ℝ (fun t : ℝ =>
      gammaGaussian γ i j (v.1 + t, v.2 + t)) 0) :
    aux_diagonalDerivative (hMultiplier γ i j) v =
      (deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
        sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2) -
      (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
        aux_diagonalDerivative (gammaGaussian γ i j) v) := by
  change aux_diagonalDerivative (fun w : RealPlane =>
    sMultiplier γ i j w.1 * sMultiplier γ i j w.2 - gaussianDifference γ i j w) v = _
  have hgaussianDifference : aux_diagonalDerivative (gaussianDifference γ i j) v =
      aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
        aux_diagonalDerivative (gammaGaussian γ i j) v := by
    unfold gaussianDifference
    exact aux_diagonalDerivative_sub hprev hcurr
  have hgaussianDifferenceDiff : DifferentiableAt ℝ (fun t : ℝ =>
      gaussianDifference γ i j (v.1 + t, v.2 + t)) 0 := by
    change DifferentiableAt ℝ
      ((fun t : ℝ => gammaGaussian γ i (j - 1) (v.1 + t, v.2 + t)) -
        fun t : ℝ => gammaGaussian γ i j (v.1 + t, v.2 + t)) 0
    exact hprev.sub hcurr
  rw [aux_diagonalDerivative_sub htensor hgaussianDifferenceDiff]
  rw [aux_diagonalDerivative_tensor hs₀ hs₁, hgaussianDifference]
end Auto
