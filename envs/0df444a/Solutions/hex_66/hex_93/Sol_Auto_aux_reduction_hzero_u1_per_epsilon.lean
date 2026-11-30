-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u1_per_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:35.366958+00:00
-- url     : https://prove2.me/submissions/ff2622cf-d49e-40c2-a7e6-1266966ef53a

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a3.hex_3d.Thm_Auto_aux_reduction_fixed_scaling_down
public import Theorems.hex_11.hex_b0.Thm_Auto_aux_reduction_fixed_scaling_up
public import Theorems.hex_28.hex_5c.Thm_Auto_aux_reduction_hzero_two_bump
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
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)) ≤
      (2 : ℝ) ^ (7 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
  let f : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)
  let g : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 p *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg
      (mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hd)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hprod : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 p) := by
    have h := aux_reduction_hzero_product_integrable (7 / 6 : ℝ) (7 / 6 : ℝ)
      d t0 (-w0) 0 (by norm_num) (by norm_num) hd ht0
    convert h using 1
    funext p
    rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
      show (0 : ℝ) - p = -p by ring, aux_scaledBracketBumpReal_neg]
  have hg : Integrable g := by
    convert hprod.const_mul (scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)) using 1
    funext p
    dsimp [g]
    ring
  have hpoint (p : ℝ) : f p ≤ g p := by
    have hup := aux_reduction_fixed_scaling_up t0 p ht0
    have hleft : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hd
    have hright : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ ht1
    dsimp [f, g]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hup hleft) hright
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g p :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hg (ae_of_all _ hpoint)
  have htwo := aux_reduction_hzero_two_bump (-w0) 0 d t0 hd ht0
  have htwo' : (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 p) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) w0 := by
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 p) =
          ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d ((-w0) - p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (0 - p) := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [show (-w0) - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
          show (0 : ℝ) - p = -p by ring, aux_scaledBracketBumpReal_neg]
      _ ≤ (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) ((-w0) - 0) := htwo
      _ = (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) w0 := by
        rw [show (-w0) - 0 = -w0 by ring, aux_scaledBracketBumpReal_neg]
  have hdown := aux_reduction_fixed_scaling_down (max d t0) (Real.sqrt 2 * w0)
    (lt_max_of_lt_left hd)
  have hdown' : scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) w0 ≤
      2 * scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) := by
    have harg : (Real.sqrt 2 * w0) / Real.sqrt 2 = w0 := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    simpa [harg] using hdown
  have hg_bound : (∫ p : ℝ, g p) ≤
      ((2 : ℝ) ^ (6 : ℕ) *
        (2 * scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0))) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
    rw [show (∫ p : ℝ, g p) =
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) by
      rw [integral_mul_const]]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) ≤
          ((2 : ℝ) ^ (6 : ℕ) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) :=
        mul_le_mul_of_nonneg_right htwo'
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
      _ ≤ ((2 : ℝ) ^ (6 : ℕ) *
          (2 * scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0))) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdown' (by positivity))
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  dsimp [f] at hint
  calc
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)) = ∫ p : ℝ, f p := by rfl
    _ ≤ ∫ p : ℝ, g p := hint
    _ ≤ ((2 : ℝ) ^ (6 : ℕ) *
        (2 * scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0))) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := hg_bound
    _ = (2 : ℝ) ^ (7 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
      ring
end Auto
