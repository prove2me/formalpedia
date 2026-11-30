-- Prove2me | solution 1 for Auto.aux_caseOne_m1_zero_to_exactSlots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:16.68161+00:00
-- url     : https://prove2.me/submissions/2aae9353-79a1-4832-aa7c-1532f23241e1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_62.hex_d7.Thm_Auto_aux_caseOne_sum_fin5
public import Theorems.hex_46.hex_44.Thm_Auto_aux_caseOne_Wone
public import Theorems.hex_a4.hex_c7.Thm_Auto_aux_caseOneExactSlotTerm_nonneg
public import Theorems.hex_3f.hex_a7.Thm_Auto_aux_caseOne_m1_orientation_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (lam : ℤ → ℝ)
    (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (w0 w1 : ℝ)
    (hu : q.2 = 0) :
    scaledBracketBumpReal 2 (lam j) w0 *
        (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) (q.1 0 j) (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (w1 - p)) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) *
        ∑ r : Fin 5,
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by
  have hraw := aux_caseOne_m1_orientation_zero w0 w1 (lam j) (q.1 0 j) (q.1 1 j)
    (hlam j).1 (hq 0 j).1 (hq 1 j).1
  have hterm0 :
      aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 =
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam j) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (3 / 2 : ℝ) ((max (q.1 0 j) (q.1 1 j)) / Real.sqrt 2)
            (Real.sqrt 2 * w1) := by
    have hWone := aux_caseOne_Wone w0 w1
    have hscale : (Real.sqrt 2)⁻¹ * max (q.1 0 j) (q.1 1 j) =
        max (q.1 0 j) (q.1 1 j) / Real.sqrt 2 := by
      rw [div_eq_mul_inv]
      ring
    simp [aux_caseOneExactSlotTerm, aux_caseOneExactSlotOf, hu,
      aux_caseOneExactM1Scale, aux_sequencePairOf, hWone, hscale]
  have hsum := aux_caseOne_sum_fin5
    (fun r : Fin 5 => aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r)
  have hnon1 := aux_caseOneExactSlotTerm_nonneg lam hlam q hq j (w0 - w1, w0 + w1) 1
  have hnon2 := aux_caseOneExactSlotTerm_nonneg lam hlam q hq j (w0 - w1, w0 + w1) 2
  have hnon3 := aux_caseOneExactSlotTerm_nonneg lam hlam q hq j (w0 - w1, w0 + w1) 3
  have hnon4 := aux_caseOneExactSlotTerm_nonneg lam hlam q hq j (w0 - w1, w0 + w1) 4
  have hsumle : aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 ≤
      ∑ r : Fin 5, aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by
    rw [hsum]
    nlinarith
  have hCtwo : 0 ≤ C_twoBumpEstimate (3 / 2) (3 / 2) := by
    unfold C_twoBumpEstimate
    norm_num
    positivity
  calc
    scaledBracketBumpReal 2 (lam j) w0 *
        (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) (q.1 0 j) (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (w1 - p)) ≤
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 0 := by
      rw [hterm0]
      simpa only [mul_assoc] using hraw
    _ ≤ C_twoBumpEstimate (3 / 2) (3 / 2) *
        ∑ r : Fin 5, aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r :=
      mul_le_mul_of_nonneg_left hsumle hCtwo
end Auto
