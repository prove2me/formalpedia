-- Prove2me | solution 1 for Auto.aux_caseOneExactSlotTerms_M2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:58.426323+00:00
-- url     : https://prove2.me/submissions/216c0a76-04a8-44c4-9b11-e81f7c5ccceb

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_46.hex_44.Thm_Auto_aux_caseOne_Wone

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (lam : ℤ → ℝ) (q : SequencePair × Fin 2)
    (j : ℤ) (w0 w1 : ℝ) (hu : q.2 = 0) :
    scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 0 j) (w0 - w1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (w0 + w1) +
      scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (w0 - w1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 1 j) (w0 + w1) +
      scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 0 j)
          (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 1 j)
          (Real.sqrt 2 * w1) =
      aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4 := by
  have hWzero : W (0 : Fin 2) (w0 - w1, w0 + w1) = (w0 - w1, w0 + w1) := by
    simp [W]
  have hWone := aux_caseOne_Wone w0 w1
  simp [aux_caseOneExactSlotTerm, aux_caseOneExactSlotOf, hu,
    aux_sequencePairOf, hWzero, hWone]
end Auto
