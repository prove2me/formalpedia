-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_u1_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:30.294242+00:00
-- url     : https://prove2.me/submissions/b6fd4600-a991-46ac-b72c-a059696eb67e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_26.hex_4b.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_simul_rescale
public import Theorems.hex_79.hex_3b.Thm_Auto_aux_caseTwo_scratch_integral_scale_pos
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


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
    (w0 w1 lam t0 t1 : ℝ) (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hlam_t0 : Real.sqrt 2 * lam ≤ t0) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1)) ≤
      4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 t0 (Real.sqrt 2 * w0) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  let c : ℝ := Real.sqrt 2
  let g : ℝ → ℝ := fun x =>
    scaledBracketBump 2 (c * lam) x * scaledBracketBump 2 t0 (c * w0 - x)
  have hscale (p : ℝ) :
      scaledBracketBump 2 lam p * scaledBracketBump 2 t0 (c * (w0 - p)) =
        c * g (c * p) := by
    rw [show c * (w0 - p) = c * w0 - c * p by ring]
    have hres := scratch_scaledBracketBump_simul_rescale 2 c lam p hsqrt
    dsimp [g]
    calc
      scaledBracketBump 2 lam p * scaledBracketBump 2 t0 (c * w0 - c * p) =
          (c * scaledBracketBump 2 (c * lam) (c * p)) *
            scaledBracketBump 2 t0 (c * w0 - c * p) := by rw [hres]
      _ = c * g (c * p) := by ring
  have hint : Integrable g := by
    have hbase : Integrable (fun x : ℝ =>
        scaledBracketBump 2 (c * lam) x * scaledBracketBump 2 t0 (c * w0 - x)) := by
      -- a bounded product of two L1 bracket profiles
      have hleft : Integrable (fun x : ℝ => scaledBracketBump 2 (c * lam) x) := by
        convert aux_integrable_scaledBracketBumpReal 2 (c * lam) (by norm_num)
          (mul_pos hsqrt hlam) using 1
        funext x
        rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      have hright : Integrable (fun x : ℝ => scaledBracketBump 2 t0 (c * w0 - x)) := by
        convert aux_integrable_scaledBracketBumpReal_translate 2 t0 (c * w0)
          (by norm_num) ht0 using 1
        funext x
        rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      have hrightNonneg (x : ℝ) : 0 ≤ scaledBracketBump 2 t0 (c * w0 - x) :=
        aux_scaledBracketBump_nonneg 2 ht0 _
      have hrightBound (x : ℝ) : scaledBracketBump 2 t0 (c * w0 - x) ≤ t0⁻¹ := by
        exact aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv ht0
      refine hleft.mul_bdd (c := t0⁻¹) hright.aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hrightNonneg x)]
      exact hrightBound x
    simpa [g] using hbase
  have htwo := twoBumpEstimate (c * w0) 0 t0 (c * lam) 2 2
    ht0 (mul_pos hsqrt hlam) hlam_t0 (by norm_num) (by norm_num)
  have htwo' :
      (∫ x : ℝ, g x) ≤
        C_twoBumpEstimate 2 2 * scaledBracketBump 2 t0 (c * w0) := by
    have hnon (x : ℝ) : 0 ≤ g x := by
      dsimp [g]
      exact mul_nonneg (aux_scaledBracketBump_nonneg 2 (mul_pos hsqrt hlam) _)
        (aux_scaledBracketBump_nonneg 2 ht0 _)
    calc
      (∫ x : ℝ, g x) = |∫ x : ℝ, g x| := (abs_of_nonneg (integral_nonneg hnon)).symm
      _ = |∫ x : ℝ,
          scaledBracketBump 2 t0 (c * w0 - x) * scaledBracketBump 2 (c * lam) (0 - x)| := by
        apply congrArg abs
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [g]
        rw [show 0 - x = -x by ring]
        rw [show scaledBracketBump 2 (c * lam) (-x) =
            scaledBracketBump 2 (c * lam) x by
          unfold scaledBracketBump
          rw [mul_neg, abs_neg]]
        ring
      _ ≤ C_twoBumpEstimate 2 2 * scaledBracketBumpReal (min 2 2) t0 (c * w0 - 0) := by
        simpa only [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq] using htwo
      _ = C_twoBumpEstimate 2 2 * scaledBracketBump 2 t0 (c * w0) := by
        norm_num [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  let b : ℝ := scaledBracketBump 2 t1 (c * w1)
  have hb : 0 ≤ b := aux_scaledBracketBump_nonneg 2 ht1 _
  calc
    (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t0 (c * (w0 - p)) *
        scaledBracketBump 2 t1 (c * w1)) =
        (∫ p : ℝ, c * g (c * p)) * b := by
      rw [integral_mul_const]
      apply congrArg (fun z : ℝ => z * b)
      apply integral_congr_ae
      filter_upwards [] with p
      rw [← hscale]
    _ = (∫ x : ℝ, g x) * b := by rw [scratch_integral_scale_pos c hsqrt g]
    _ ≤ (C_twoBumpEstimate 2 2 * scaledBracketBump 2 t0 (c * w0)) * b :=
      mul_le_mul_of_nonneg_right htwo' hb
    _ ≤ 4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 t0 (c * w0) * b := by
      have hfour : 1 ≤ (4 : ℝ) := by norm_num
      have htwoNonneg : 0 ≤ C_twoBumpEstimate 2 2 := by
        norm_num [C_twoBumpEstimate]
      have hnon : 0 ≤ C_twoBumpEstimate 2 2 * scaledBracketBump 2 t0 (c * w0) * b := by
        exact mul_nonneg (mul_nonneg htwoNonneg
          (aux_scaledBracketBump_nonneg 2 ht0 _)) hb
      nlinarith
    _ = 4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 t0 (Real.sqrt 2 * w0) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1) := by rfl
end Auto.aux_caseTwo
