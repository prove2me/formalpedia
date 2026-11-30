-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_representation_from_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:09.749737+00:00
-- url     : https://prove2.me/submissions/21a0d133-9df8-4efc-ae86-5ec9a9a7f114

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (rho : ℝ → ℝ)
    (Ptail : ℝ → ℝ)
    (hparts :
      (∫ p : ℝ, rho p * hMultiplier γ i j (v.1 - p, v.2 - p)) =
        -∫ p : ℝ, Ptail p *
          fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1)
    (hfderiv : ∀ p : ℝ,
      fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1 =
        -aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hrho : rho = nMultiplierRho γ hkn ι i j) :
    nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      Ptail p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by
  unfold nMultiplier
  rw [← hrho]
  calc
    (∫ q : ℝ, hMultiplier γ i j (v.1 - q, v.2 - q) * rho q) =
        ∫ q : ℝ, rho q * hMultiplier γ i j (v.1 - q, v.2 - q) := by
      apply integral_congr_ae
      filter_upwards [] with q
      ring
    _ = -∫ p : ℝ, Ptail p *
        fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1 := hparts
    _ = ∫ p : ℝ,
        Ptail p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by
      rw [show (fun p : ℝ => Ptail p *
          fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1) =
          (fun p : ℝ => -(Ptail p *
            aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))) by
          funext p
          rw [hfderiv p]
          ring]
      rw [integral_neg]
      ring
end Auto.aux_caseTwo
