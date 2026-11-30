-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_primitive_fderiv_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:43.371108+00:00
-- url     : https://prove2.me/submissions/d0527052-780f-4625-acb2-6f887768bed0

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_76.hex_13.Thm_Auto_aux_caseTwo_scratch_integrable_mul_fderiv_from_package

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
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (R : ℝ → ℝ) (hRcont : Continuous R)
    (hfderiv : ∀ p : ℝ,
      fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1 =
        -aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)))) :
    Integrable (fun p : ℝ => R p *
      fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1) := by
  let B : (SequencePair × Fin 2) → ℝ → ℝ := fun q p =>
    ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)
  have hbound (p : ℝ) :
      |fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1| ≤
        C_hKernelDerivativeEstimateGaussianDomination * (P.map fun q => B q p).sum := by
    rw [hfderiv p, abs_neg]
    simpa [B] using hP.2.2 (v.1 - p, v.2 - p) j
  apply scratch_integrable_mul_fderiv_from_package hRcont P
    C_hKernelDerivativeEstimateGaussianDomination B hbound
  intro q hq
  simpa [B] using hint q hq
end Auto.aux_caseTwo
