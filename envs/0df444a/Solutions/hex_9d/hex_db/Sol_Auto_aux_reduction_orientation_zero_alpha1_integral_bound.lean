-- Prove2me | solution 1 for Auto.aux_reduction_orientation_zero_alpha1_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:21.771532+00:00
-- url     : https://prove2.me/submissions/20cddecf-3acc-4167-98ab-4140622ff3cb

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d9.hex_b1.Thm_Auto_aux_reduction_two_bump_seven_six
public import Theorems.hex_81.hex_8d.Thm_Auto_aux_reduction_seven_six_product_integrable
public import Theorems.hex_ba.hex_51.Thm_Auto_aux_reduction_mixed_zero_bound
public import Theorems.hex_fa.hex_09.Thm_Auto_aux_reduction_mixed_one_bound
public import Theorems.hex_53.hex_b5.Thm_Auto_aux_bumpTriangleReal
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
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (ht0lam : t0 ≤ lam) (ht1lam : t1 ≤ lam) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by
  let f : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)
  let g0 : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 w1
  let g1 : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 w1
  have hC : C_bumpTriangle (1 / 2 : ℝ) (1 / 2 : ℝ)
      (7 / 6 : ℝ) (7 / 6 : ℝ) = 1 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde]
  have hpoint (p : ℝ) : f p ≤ g0 p + g1 p := by
    have htri := aux_bumpTriangleReal
      (n₀ := (7 / 6 : ℝ)) (n₁ := (7 / 6 : ℝ))
      (u := w1 + p) (v := w1 - p) (w := w1)
      (s₀ := t0) (s₁ := t1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
      (by ring : w1 = (1 / 2 : ℝ) * (w1 + p) + (1 / 2 : ℝ) * (w1 - p))
    rw [hC] at htri
    have htri' :
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) ≤
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
      simpa using htri
    have hmult := mul_le_mul_of_nonneg_left htri'
      (aux_scaledBracketBumpReal_nonneg (7 / 6 : ℝ) lam (w0 + p) hlam)
    dsimp [f, g0, g1]
    rw [show -w0 - p = -(w0 + p) by ring, aux_scaledBracketBumpReal_neg,
      show -w1 - p = -(w1 + p) by ring, aux_scaledBracketBumpReal_neg]
    convert hmult using 1
    · rfl
    · ring
    · ring
  have hg0 : Integrable g0 := by
    have hbase := aux_reduction_seven_six_product_integrable (-w0) (-w1) lam t0 hlam ht0
    simpa [g0] using hbase.mul_const
      (scaledBracketBumpReal (7 / 6 : ℝ) t1 w1)
  have hg1 : Integrable g1 := by
    have hbase := aux_reduction_seven_six_product_integrable (-w0) w1 lam t1 hlam ht1
    simpa [g1] using hbase.mul_const
      (scaledBracketBumpReal (7 / 6 : ℝ) t0 w1)
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg
      (mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hmono : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g0 p + g1 p :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hfnon) (hg0.add hg1)
      (Filter.Eventually.of_forall hpoint)
  have hpair0 :
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p)) ≤
        (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) := by
    have hneg :
        scaledBracketBumpReal (7 / 6 : ℝ) lam ((-w0) - (-w1)) =
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) := by
      rw [show -w0 - -w1 = -(w0 - w1) by ring,
        aux_scaledBracketBumpReal_neg]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p)) ≤
        (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max lam t0) ((-w0) - (-w1)) :=
        aux_reduction_two_bump_seven_six (-w0) (-w1) lam t0 hlam ht0
      _ = (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) := by
        rw [max_eq_left ht0lam, hneg]
  have hpair1 :
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
        (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) := by
    have hneg :
        scaledBracketBumpReal (7 / 6 : ℝ) lam ((-w0) - w1) =
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) := by
      rw [show -w0 - w1 = -(w0 + w1) by ring,
        aux_scaledBracketBumpReal_neg]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
        (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max lam t1) ((-w0) - w1) :=
        aux_reduction_two_bump_seven_six (-w0) w1 lam t1 hlam ht1
      _ = (2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) := by
        rw [max_eq_left ht1lam, hneg]
  have ht1non : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht1
  have ht0non : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht0
  have hI0 : (∫ p : ℝ, g0 p) ≤ (2 : ℝ) ^ (6 : ℕ) *
      (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 w1) := by
    rw [show (∫ p : ℝ, g0 p) =
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 by
      rw [integral_mul_const]]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (-w1 - p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 ≤
        ((2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 :=
        mul_le_mul_of_nonneg_right hpair0 ht1non
      _ = (2 : ℝ) ^ (6 : ℕ) *
          (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 w1) := by ring
  have hI1 : (∫ p : ℝ, g1 p) ≤ (2 : ℝ) ^ (6 : ℕ) *
      (scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1)) := by
    rw [show (∫ p : ℝ, g1 p) =
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 by
      rw [integral_mul_const]]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (-w0 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 ≤
        ((2 : ℝ) ^ (6 : ℕ) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 :=
        mul_le_mul_of_nonneg_right hpair1 ht0non
      _ = (2 : ℝ) ^ (6 : ℕ) *
          (scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1)) := by ring
  have hmix0 := aux_reduction_mixed_zero_bound w0 w1 lam t1 hlam ht1
  have hmix1 :
      scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) ≤
      8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by
    convert aux_reduction_mixed_one_bound w0 w1 lam t0 hlam ht0 using 1; ring
  have hsum : (2 : ℝ) ^ (6 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1) +
      (2 : ℝ) ^ (6 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by
    norm_num [pow_succ] at hmix0 hmix1 ⊢
    nlinarith
  change (∫ p : ℝ, f p) ≤ _
  calc
    (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g0 p + g1 p := hmono
    _ = (∫ p : ℝ, g0 p) + ∫ p : ℝ, g1 p := integral_add hg0 hg1
    _ ≤ _ := add_le_add hI0 hI1 |>.trans hsum
end Auto
