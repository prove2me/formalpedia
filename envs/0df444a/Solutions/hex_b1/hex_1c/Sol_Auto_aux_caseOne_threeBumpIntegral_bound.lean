-- Prove2me | solution 1 for Auto.aux_caseOne_threeBumpIntegral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:26.434919+00:00
-- url     : https://prove2.me/submissions/06c7e1d2-a56c-4d3f-be4c-7e5f5dcf9dc3

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_fd.hex_1d.Thm_Auto_aux_caseOne_scaledBracketBumpReal_product_integrable
public import Theorems.hex_53.hex_b5.Thm_Auto_aux_bumpTriangleReal
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (ht₀lam : t₀ ≤ lam) (ht₁lam : t₁ ≤ lam) :
    (∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) ≤
      C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁ +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁) := by
  let C : ℝ := C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2)
  let B : ℝ := C_twoBumpEstimate (3 / 2) (3 / 2)
  let f : ℝ → ℝ := fun p => scaledBracketBumpReal 2 lam (w₀ + p) *
    scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
    scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)
  let g₀ : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal 2 lam (w₀ + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p)) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁
  let g₁ : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal 2 lam (w₀ + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁
  have hC : 0 ≤ C := by
    have htilde : 0 ≤ C_bumpTriangleTilde (-(1 / 2 : ℝ)) (1 / 2) := by
      unfold C_bumpTriangleTilde
      positivity
    dsimp [C, C_bumpTriangle]
    exact (Real.rpow_nonneg htilde _).trans (le_max_left _ _)
  have hB : 0 ≤ B := by
    dsimp [B, C_twoBumpEstimate]
    norm_num
    positivity
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    apply mul_nonneg
    · apply mul_nonneg
      · exact aux_scaledBracketBumpReal_nonneg _ _ _ hlam
      · exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₀
    · exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  have hprod₀ : Integrable (fun p : ℝ =>
      scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p)) := by
    have h := aux_caseOne_scaledBracketBumpReal_product_integrable
      2 (3 / 2 : ℝ) lam t₀ (-w₀) (-w₁) (by norm_num) (by norm_num) hlam ht₀
    convert h using 1
    funext p
    rw [show (-w₀) - p = -(w₀ + p) by ring, aux_scaledBracketBumpReal_neg]
  have hprod₁ : Integrable (fun p : ℝ =>
      scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) := by
    have h := aux_caseOne_scaledBracketBumpReal_product_integrable
      2 (3 / 2 : ℝ) lam t₁ (-w₀) w₁ (by norm_num) (by norm_num) hlam ht₁
    convert h using 1
    funext p
    rw [show (-w₀) - p = -(w₀ + p) by ring, aux_scaledBracketBumpReal_neg]
  have hg₀ : Integrable g₀ := by
    convert hprod₀.const_mul (scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁) using 1
    funext p
    dsimp [g₀]
    ring
  have hg₁ : Integrable g₁ := by
    convert hprod₁.const_mul (scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁) using 1
    funext p
    dsimp [g₁]
    ring
  have hmajor : Integrable (fun p : ℝ => C * (g₀ p + g₁ p)) :=
    (hg₀.add hg₁).const_mul C
  have hpoint (p : ℝ) : f p ≤ C * (g₀ p + g₁ p) := by
    have htri := aux_bumpTriangleReal
      (n₀ := (3 / 2 : ℝ)) (n₁ := (3 / 2 : ℝ))
      (c₀ := -(1 / 2 : ℝ)) (c₁ := (1 / 2 : ℝ))
      (u := -w₁ - p) (v := w₁ - p) (w := w₁) (s₀ := t₀) (s₁ := t₁)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht₀ ht₁
      (by ring)
    have hlamB : 0 ≤ scaledBracketBumpReal 2 lam (w₀ + p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hlam
    dsimp [f, g₀, g₁]
    calc
      scaledBracketBumpReal 2 lam (w₀ + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p) =
          scaledBracketBumpReal 2 lam (w₀ + p) *
            (scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) := by ring
      _ ≤ scaledBracketBumpReal 2 lam (w₀ + p) *
          (C * (scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁ +
            scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁ *
              scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p))) :=
          mul_le_mul_of_nonneg_left htri hlamB
      _ = C * (((scaledBracketBumpReal 2 lam (w₀ + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁) +
          ((scaledBracketBumpReal 2 lam (w₀ + p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁)) := by ring
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, C * (g₀ p + g₁ p) :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hmajor (ae_of_all _ hpoint)
  have hnon₀ (p : ℝ) : 0 ≤
      scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) := by
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)
  have hnon₁ (p : ℝ) : 0 ≤
      scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p) := by
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₁)
  have htwo₀raw := twoBumpEstimate (-w₀) (-w₁) lam t₀ 2 (3 / 2 : ℝ)
    hlam ht₀ ht₀lam (by norm_num) (by norm_num)
  have htwo₁raw := twoBumpEstimate (-w₀) w₁ lam t₁ 2 (3 / 2 : ℝ)
    hlam ht₁ ht₁lam (by norm_num) (by norm_num)
  have htwo₀ : (∫ p : ℝ,
      scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p)) ≤
      B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) := by
    rw [← abs_of_nonneg (integral_nonneg hnon₀)]
    calc
      |∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p)| =
          |∫ p : ℝ, scaledBracketBumpReal 2 lam ((-w₀) - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ ((-w₁) - p)| := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with p
            rw [show w₀ + p = -((-w₀) - p) by ring, aux_scaledBracketBumpReal_neg]
      _ ≤ C_twoBumpEstimate 2 (3 / 2 : ℝ) *
          scaledBracketBumpReal (min 2 (3 / 2 : ℝ)) lam ((-w₀) - (-w₁)) := htwo₀raw
      _ = B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) := by
        dsimp [B, C_twoBumpEstimate]
        rw [show -w₀ - -w₁ = -(w₀ - w₁) by ring, aux_scaledBracketBumpReal_neg]
        norm_num
  have htwo₁ : (∫ p : ℝ,
      scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) ≤
      B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) := by
    rw [← abs_of_nonneg (integral_nonneg hnon₁)]
    calc
      |∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)| =
          |∫ p : ℝ, scaledBracketBumpReal 2 lam ((-w₀) - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)| := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with p
            rw [show w₀ + p = -((-w₀) - p) by ring, aux_scaledBracketBumpReal_neg]
      _ ≤ C_twoBumpEstimate 2 (3 / 2 : ℝ) *
          scaledBracketBumpReal (min 2 (3 / 2 : ℝ)) lam ((-w₀) - w₁) := htwo₁raw
      _ = B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) := by
        dsimp [B, C_twoBumpEstimate]
        rw [show -w₀ - w₁ = -(w₀ + w₁) by ring, aux_scaledBracketBumpReal_neg]
        norm_num
  have hg₀bound : (∫ p : ℝ, g₀ p) ≤
      B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁ := by
    rw [show (∫ p : ℝ, g₀ p) =
      (∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁ by
      rw [integral_mul_const]
      ]
    exact mul_le_mul_of_nonneg_right htwo₀
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₁)
  have hg₁bound : (∫ p : ℝ, g₁ p) ≤
      B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁ := by
    rw [show (∫ p : ℝ, g₁ p) =
      (∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁ by
      rw [integral_mul_const]
      ]
    exact mul_le_mul_of_nonneg_right htwo₁
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)
  dsimp [f] at hint
  calc
    (∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) = ∫ p : ℝ, f p := by rfl
    _ ≤ ∫ p : ℝ, C * (g₀ p + g₁ p) := hint
    _ = C * ((∫ p : ℝ, g₀ p) + ∫ p : ℝ, g₁ p) := by
      rw [integral_const_mul, integral_add hg₀ hg₁]
    _ ≤ C * ((B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁) +
      (B * scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁)) :=
      mul_le_mul_of_nonneg_left (add_le_add hg₀bound hg₁bound) hC
    _ = C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁ +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁) := by
      dsimp [C, B]
      ring
end Auto
