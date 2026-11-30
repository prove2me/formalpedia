-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_u1_oneSlot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:09.857578+00:00
-- url     : https://prove2.me/submissions/f58ea68e-87fd-44e0-9b29-deee523b9312

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_9b.hex_f7.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_twoBumpIntegral_max_two
public import Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
public import Theorems.hex_3a.hex_90.Thm_Auto_aux_caseThree_scratch_scaledBracketBump_scale_le_two
public import Theorems.hex_66.hex_eb.Thm_Auto_aux_caseThree_scratch_caseThree_simul_rescale
public import Theorems.hex_be.hex_88.Thm_Auto_aux_caseThree_scratch_caseThree_integral_scale_pos
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1)) ≤
      2 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (max lam t0) (Real.sqrt 2 * w0) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1) := by
  let c : ℝ := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc1 : 1 ≤ c := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc2 : c ≤ 2 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let g : ℝ → ℝ := fun x =>
    scaledBracketBump 2 (c * lam) x * scaledBracketBump 2 t0 (c * w0 - x)
  have hscale (p : ℝ) :
      scaledBracketBump 2 lam p * scaledBracketBump 2 t0 (c * (w0 - p)) =
        c * g (c * p) := by
    rw [show c * (w0 - p) = c * w0 - c * p by ring]
    have hres := scratch_caseThree_simul_rescale 2 c lam p hc
    dsimp [g]
    calc
      scaledBracketBump 2 lam p * scaledBracketBump 2 t0 (c * w0 - c * p) =
          (c * scaledBracketBump 2 (c * lam) (c * p)) *
            scaledBracketBump 2 t0 (c * w0 - c * p) := by rw [hres]
      _ = c * g (c * p) := by ring
  have htwoBase :=
    aux_caseTwo.ScratchCase2Fourier.scratch_twoBumpIntegral_max_two
      0 (c * w0) (c * lam) t0 (mul_pos hc hlam) ht0
  have htwo :
      (∫ x : ℝ, g x) ≤
        C_twoBumpEstimate 2 2 *
          scaledBracketBump 2 (max (c * lam) t0) (c * w0) := by
    calc
      (∫ x : ℝ, g x) = ∫ x : ℝ,
          scaledBracketBump 2 (c * lam) (0 - x) *
            scaledBracketBump 2 t0 (c * w0 - x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [g]
        rw [show 0 - x = -x by ring,
          aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg]
      _ ≤ C_twoBumpEstimate 2 2 *
          scaledBracketBump 2 (max (c * lam) t0) (0 - c * w0) := htwoBase
      _ = C_twoBumpEstimate 2 2 *
          scaledBracketBump 2 (max (c * lam) t0) (c * w0) := by
        rw [show 0 - c * w0 = -(c * w0) by ring,
          aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg]
  let r : ℝ := max lam t0
  let s : ℝ := max (c * lam) t0
  have hr : 0 < r := lt_max_of_lt_left hlam
  have hs : 0 < s := lt_max_of_lt_left (mul_pos hc hlam)
  have hrs : r ≤ s := by
    dsimp [r, s]
    apply max_le
    · have hcl : lam ≤ c * lam := by
        simpa using (mul_le_mul_of_nonneg_right hc1 hlam.le)
      exact hcl.trans (le_max_left _ _)
    · exact le_max_right _ _
  have hsr : s ≤ 2 * r := by
    dsimp [r, s]
    apply max_le
    · calc
        c * lam ≤ 2 * lam := mul_le_mul_of_nonneg_right hc2 hlam.le
        _ ≤ 2 * max lam t0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · calc
        t0 ≤ 2 * t0 := by nlinarith
        _ ≤ 2 * max lam t0 :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (show (0 : ℝ) ≤ 2 by norm_num)
  have hcompare (x : ℝ) :
      scaledBracketBump 2 s x ≤ 2 * scaledBracketBump 2 r x :=
    scratch_scaledBracketBump_scale_le_two hr hs hrs hsr
  let b : ℝ := scaledBracketBump 2 t1 (c * w1)
  have hb : 0 ≤ b := aux_scaledBracketBump_nonneg 2 ht1 _
  have htwoNonneg : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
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
    _ = (∫ x : ℝ, g x) * b := by
      rw [scratch_caseThree_integral_scale_pos c hc g]
    _ ≤ (C_twoBumpEstimate 2 2 * scaledBracketBump 2 s (c * w0)) * b := by
      exact mul_le_mul_of_nonneg_right (by simpa [s] using htwo) hb
    _ ≤ (C_twoBumpEstimate 2 2 * (2 * scaledBracketBump 2 r (c * w0))) * b := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left (hcompare (c * w0)) htwoNonneg
      · exact hb
    _ = 2 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (max lam t0) (Real.sqrt 2 * w0) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1) := by
      dsimp [b, r, c]
      ring
end Auto.aux_caseThree
