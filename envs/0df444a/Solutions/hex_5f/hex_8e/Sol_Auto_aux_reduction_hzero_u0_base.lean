-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u0_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:31.159228+00:00
-- url     : https://prove2.me/submissions/78b214de-77fd-4e9d-93d0-c5f252a0599d

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_28.hex_5c.Thm_Auto_aux_reduction_hzero_two_bump
public import Theorems.hex_21.hex_cc.Thm_Auto_aux_reduction_hzero_bump_triangle
public import Theorems.hex_7f.hex_d0.Thm_Auto_aux_reduction_hzero_product_integrable
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 w1) := by
  let f : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)
  let g0 : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 w1
  let g1 : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 w1
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg
      (mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hd)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hprod0 : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) := by
    have h := aux_reduction_hzero_product_integrable (7 / 6 : ℝ) (7 / 6 : ℝ)
      d t0 (-w0) (-w1) (by norm_num) (by norm_num) hd ht0
    convert h using 1
    funext p
    rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
      show (-w1) - p = -(w1 + p) by ring, aux_scaledBracketBumpReal_neg]
  have hprod1 : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by
    have h := aux_reduction_hzero_product_integrable (7 / 6 : ℝ) (7 / 6 : ℝ)
      d t1 (-w0) w1 (by norm_num) (by norm_num) hd ht1
    convert h using 1
    funext p
    rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg]
  have hg0 : Integrable g0 := by
    convert hprod0.const_mul (scaledBracketBumpReal (7 / 6 : ℝ) t1 w1) using 1
    funext p
    dsimp [g0]
    ring
  have hg1 : Integrable g1 := by
    convert hprod1.const_mul (scaledBracketBumpReal (7 / 6 : ℝ) t0 w1) using 1
    funext p
    dsimp [g1]
    ring
  have hmajor : Integrable (fun p : ℝ => g0 p + g1 p) := hg0.add hg1
  have hpoint (p : ℝ) : f p ≤ g0 p + g1 p := by
    have htri := aux_reduction_hzero_bump_triangle t0 t1 w1 p ht0 ht1
    have hdB : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hd
    dsimp [f, g0, g1]
    calc
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) =
          scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
            (scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by ring
      _ ≤ scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          (scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
            scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) :=
          mul_le_mul_of_nonneg_left htri hdB
      _ = ((scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 w1) +
          ((scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 w1) := by ring
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g0 p + g1 p :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hmajor (ae_of_all _ hpoint)
  have htwo0 := aux_reduction_hzero_two_bump (-w0) (-w1) d t0 hd ht0
  have htwo1 := aux_reduction_hzero_two_bump (-w0) w1 d t1 hd ht1
  have htwo0' : (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) := by
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) =
          ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d ((-w0) - p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 ((-w1) - p) := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
          show (-w1) - p = -(w1 + p) by ring, aux_scaledBracketBumpReal_neg]
      _ ≤ (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) ((-w0) - (-w1)) := htwo0
      _ = (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) := by
        rw [show (-w0) - (-w1) = -(w0 - w1) by ring,
          aux_scaledBracketBumpReal_neg]
  have htwo1' : (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) := by
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) =
          ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d ((-w0) - p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg]
      _ ≤ (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) ((-w0) - w1) := htwo1
      _ = (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) := by
        rw [show (-w0) - w1 = -(w0 + w1) by ring,
          aux_scaledBracketBumpReal_neg]
  have hg0bound : (∫ p : ℝ, g0 p) ≤
      ((2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 := by
    rw [show (∫ p : ℝ, g0 p) =
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 by
      rw [integral_mul_const]]
    exact mul_le_mul_of_nonneg_right htwo0'
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hg1bound : (∫ p : ℝ, g1 p) ≤
      ((2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 := by
    rw [show (∫ p : ℝ, g1 p) =
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 by
      rw [integral_mul_const]]
    exact mul_le_mul_of_nonneg_right htwo1'
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
  dsimp [f] at hint
  calc
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) = ∫ p : ℝ, f p := by rfl
    _ ≤ ∫ p : ℝ, g0 p + g1 p := hint
    _ = (∫ p : ℝ, g0 p) + ∫ p : ℝ, g1 p := by rw [integral_add hg0 hg1]
    _ ≤ ((2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
        ((2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 :=
      add_le_add hg0bound hg1bound
    _ = (2 : ℝ) ^ (6 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 w1) := by ring
end Auto
