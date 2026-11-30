-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_u1_primitive_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:25.83664+00:00
-- url     : https://prove2.me/submissions/c6e51e05-283c-4154-9411-ac210ece3091

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7a.hex_84.Thm_Auto_aux_kernelBracketProduct_nonneg
public import Theorems.hex_24.hex_1d.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_kernelBracket
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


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
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lambda A r : ℝ) (R : ℝ → ℝ)
    (hqu : q.2 = 1) (hq0 : SpacedSequence (q.1 0)) (hq1 : SpacedSequence (q.1 1))
    (hlambda : 0 < lambda) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hscale : Real.sqrt 2 * lambda ≤ q.1 0 j)
    (hratio : lambda * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤ r)
    (hR : ∀ p : ℝ, |R p| ≤ A * lambda * scaledBracketBump 2 lambda p)
    (hint : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lambda p *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) :
    (∫ p : ℝ, |R p| * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) ≤
      4 * A * r * C_twoBumpEstimate 2 2 *
        aux_kernelBracketProduct q j (w0 - w1, w0 + w1) := by
  let L : ℝ := (q.1 0 j)⁻¹ + (q.1 1 j)⁻¹
  let B : ℝ → ℝ := fun p =>
    aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)
  let T : ℝ := aux_kernelBracketProduct q j (w0 - w1, w0 + w1)
  have ht0 : 0 < q.1 0 j := (hq0 j).1
  have ht1 : 0 < q.1 1 j := (hq1 j).1
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hB (p : ℝ) : 0 ≤ B p := by
    dsimp [B]
    exact aux_kernelBracketProduct_nonneg q (by
      intro s
      fin_cases s
      · exact hq0
      · exact hq1) j _
  have hT : 0 ≤ T := by
    dsimp [T]
    exact aux_kernelBracketProduct_nonneg q (by
      intro s
      fin_cases s
      · exact hq0
      · exact hq1) j _
  have hproductNonneg (p : ℝ) : 0 ≤ scaledBracketBump 2 lambda p * B p :=
    mul_nonneg (aux_scaledBracketBump_nonneg 2 hlambda _) (hB p)
  have hright : Integrable (fun p : ℝ => A * lambda * L *
      (scaledBracketBump 2 lambda p * B p)) := by
    exact hint.const_mul _
  have hpoint (p : ℝ) : |R p| * L * B p ≤ A * lambda * L *
      (scaledBracketBump 2 lambda p * B p) := by
    calc
      |R p| * L * B p = |R p| * (L * B p) := by ring
      _ ≤ (A * lambda * scaledBracketBump 2 lambda p) * (L * B p) :=
        mul_le_mul_of_nonneg_right (hR p) (mul_nonneg hL (hB p))
      _ = A * lambda * L * (scaledBracketBump 2 lambda p * B p) := by ring
  have hleftnon (p : ℝ) : 0 ≤ |R p| * L * B p :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hL) (hB p)
  have hU1 := scratch_caseTwo_u1_kernelBracket q j w0 w1 lambda hqu ht0 ht1
    hlambda hscale
  have hU1' : (∫ p : ℝ, scaledBracketBump 2 lambda p * B p) ≤
      4 * C_twoBumpEstimate 2 2 * T := by
    simpa [B, T, aux_kernelBracketProduct, mul_assoc] using hU1
  have hIntegralNonneg : 0 ≤ ∫ p : ℝ, scaledBracketBump 2 lambda p * B p :=
    integral_nonneg hproductNonneg
  have hCtwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  have hI :
      (∫ p : ℝ, |R p| * L * B p) ≤
        A * lambda * L * (∫ p : ℝ, scaledBracketBump 2 lambda p * B p) := by
    calc
      (∫ p : ℝ, |R p| * L * B p) ≤
          ∫ p : ℝ, A * lambda * L * (scaledBracketBump 2 lambda p * B p) :=
        integral_mono_of_nonneg (ae_of_all _ hleftnon) hright (ae_of_all _ hpoint)
      _ = A * lambda * L * (∫ p : ℝ, scaledBracketBump 2 lambda p * B p) := by
        rw [integral_const_mul]
  have hAL : 0 ≤ A * (lambda * L) := mul_nonneg hA (mul_nonneg hlambda.le hL)
  have hAr : 0 ≤ A * r := mul_nonneg hA hr
  change (∫ p : ℝ, |R p| * L * B p) ≤ 4 * A * r * C_twoBumpEstimate 2 2 * T
  calc
    (∫ p : ℝ, |R p| * L * B p) ≤
        A * lambda * L * (∫ p : ℝ, scaledBracketBump 2 lambda p * B p) := hI
    _ = A * (lambda * L) * (∫ p : ℝ, scaledBracketBump 2 lambda p * B p) := by ring
    _ ≤ A * r * (∫ p : ℝ, scaledBracketBump 2 lambda p * B p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hA) hIntegralNonneg
    _ ≤ A * r * (4 * C_twoBumpEstimate 2 2 * T) :=
      mul_le_mul_of_nonneg_left hU1' hAr
    _ = 4 * A * r * C_twoBumpEstimate 2 2 * T := by ring
end Auto.aux_caseTwo
