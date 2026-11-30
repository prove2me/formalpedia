-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_u0_primitive_kernelBracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:22.175675+00:00
-- url     : https://prove2.me/submissions/57f391e0-02f8-4739-bc2e-e3f61b4c3ecc

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_53.hex_f0.Thm_Auto_aux_caseTwo_scratch_caseTwo_u0_primitive_scalar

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
theorem _root_.solution
    (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane)
    (lam A r : ℝ) (R : ℝ → ℝ)
    (hqu : q.2 = 0) (hq₀ : SpacedSequence (q.1 0))
    (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hratio : lam * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤ r)
    (hR : ∀ p : ℝ, |R p| ≤ A * lam * scaledBracketBump 2 lam p)
    (hint : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lam p *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p))))
    (hscalar :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          (scaledBracketBump 2 (q.1 0 j) (v.1 - p) *
            scaledBracketBump 2 (q.1 1 j) (v.2 - p)))) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
          ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          (scaledBracketBump 2 (q.1 0 j) v.1 *
              scaledBracketBump 2 (max lam (q.1 1 j)) v.2 +
            scaledBracketBump 2 lam v.1 *
              scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
            scaledBracketBump 2 lam ((v.1 + v.2) / Real.sqrt 2) *
              scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
                ((v.1 - v.2) / Real.sqrt 2))) :
    (∫ p : ℝ, |R p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤
      9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 (q.1 0 j) v.1 *
            scaledBracketBump 2 (max lam (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam v.1 *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam ((v.1 + v.2) / Real.sqrt 2) *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
              ((v.1 - v.2) / Real.sqrt 2)) := by
  have ht₀ : 0 < q.1 0 j := (hq₀ j).1
  have ht₁ : 0 < q.1 1 j := (hq₁ j).1
  have hint' : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lam p *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          (scaledBracketBump 2 (q.1 0 j) (v.1 - p) *
            scaledBracketBump 2 (q.1 1 j) (v.2 - p)))) := by
    simpa [aux_kernelBracketProduct, hqu, W] using hint
  have hmain := scratch_caseTwo_u0_primitive_scalar v.1 v.2 lam (q.1 0 j) (q.1 1 j)
    A r R hlam ht₀ ht₁ hA hr hratio hR hint' hscalar
  simpa [aux_kernelBracketProduct, hqu, W] using hmain
end Auto.aux_caseTwo
