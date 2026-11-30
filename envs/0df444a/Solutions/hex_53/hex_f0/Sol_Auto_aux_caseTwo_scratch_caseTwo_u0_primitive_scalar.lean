-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_u0_primitive_scalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:36.061952+00:00
-- url     : https://prove2.me/submissions/d800883e-7c23-4214-ae89-eeebb0035d8b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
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
    (v₀ v₁ lam t₀ t₁ A r : ℝ) (R : ℝ → ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hratio : lam * (t₀⁻¹ + t₁⁻¹) ≤ r)
    (hR : ∀ p : ℝ, |R p| ≤ A * lam * scaledBracketBump 2 lam p)
    (hint : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lam p *
        ((t₀⁻¹ + t₁⁻¹) *
          (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) )
    (hscalar :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        ((t₀⁻¹ + t₁⁻¹) *
          (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
          (t₀⁻¹ + t₁⁻¹) *
          (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
            scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
            scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
              scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2))) :
    (∫ p : ℝ, |R p| *
      ((t₀⁻¹ + t₁⁻¹) *
        (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
      9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
          scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
            scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2)) := by
  have _hr : 0 ≤ r := hr
  let κ : ℝ := t₀⁻¹ + t₁⁻¹
  let K : ℝ → ℝ := fun p =>
    scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)
  let S : ℝ :=
    scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
      scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
      scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
        scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2)
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    exact add_nonneg (inv_nonneg.mpr ht₀.le) (inv_nonneg.mpr ht₁.le)
  have hK (p : ℝ) : 0 ≤ K p := by
    dsimp [K]
    exact mul_nonneg (aux_scaledBracketBump_nonneg 2 ht₀ _)
      (aux_scaledBracketBump_nonneg 2 ht₁ _)
  have hleftNonneg (p : ℝ) : 0 ≤ |R p| * (κ * K p) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg hκ (hK p))
  have hright : Integrable (fun p : ℝ => A * lam *
      (scaledBracketBump 2 lam p * (κ * K p))) := by
    convert hint.const_mul (A * lam) using 1
  have hpoint (p : ℝ) : |R p| * (κ * K p) ≤ A * lam *
      (scaledBracketBump 2 lam p * (κ * K p)) := by
    calc
      |R p| * (κ * K p) ≤ (A * lam * scaledBracketBump 2 lam p) * (κ * K p) :=
        mul_le_mul_of_nonneg_right (hR p) (mul_nonneg hκ (hK p))
      _ = A * lam * (scaledBracketBump 2 lam p * (κ * K p)) := by ring
  have hmajor :
      (∫ p : ℝ, |R p| * (κ * K p)) ≤
        A * lam * (∫ p : ℝ, scaledBracketBump 2 lam p * (κ * K p)) := by
    calc
      (∫ p : ℝ, |R p| * (κ * K p)) ≤
          ∫ p : ℝ, A * lam * (scaledBracketBump 2 lam p * (κ * K p)) :=
        integral_mono_of_nonneg (ae_of_all _ hleftNonneg) hright (ae_of_all _ hpoint)
      _ = A * lam * (∫ p : ℝ, scaledBracketBump 2 lam p * (κ * K p)) := by
        rw [integral_const_mul]
  have hscalar' : (∫ p : ℝ, scaledBracketBump 2 lam p * (κ * K p)) ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * κ * S := by
    simpa [κ, K, S] using hscalar
  have hS : 0 ≤ S := by
    dsimp [S]
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (aux_scaledBracketBump_nonneg 2 ht₀ _)
          (aux_scaledBracketBump_nonneg 2 (lt_max_of_lt_right ht₁) _)
      · exact mul_nonneg (aux_scaledBracketBump_nonneg 2 hlam _)
          (aux_scaledBracketBump_nonneg 2 (lt_max_of_lt_left ht₀) _)
    · exact mul_nonneg (aux_scaledBracketBump_nonneg 2 hlam _)
        (aux_scaledBracketBump_nonneg 2 (lt_max_of_lt_left ht₀) _)
  have hC : 0 ≤ C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, C_twoBumpEstimate,
      Real.rpow_natCast]
  have hAlam : 0 ≤ A * lam := mul_nonneg hA hlam.le
  have hscale : A * lam *
      (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * κ * S) ≤
      9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S := by
    have h9A : 0 ≤ (9 : ℝ) * A := mul_nonneg (by norm_num) hA
    have hCS : 0 ≤ C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S :=
      mul_nonneg hC hS
    calc
      A * lam * (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * κ * S) =
          9 * A * (lam * κ) * (C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S) := by ring
      _ ≤ 9 * A * r * (C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio h9A) hCS
      _ = 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S := by ring
  change (∫ p : ℝ, |R p| * (κ * K p)) ≤
    9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S
  calc
    (∫ p : ℝ, |R p| * (κ * K p)) ≤
        A * lam * (∫ p : ℝ, scaledBracketBump 2 lam p * (κ * K p)) := hmajor
    _ ≤ A * lam * (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * κ * S) :=
      mul_le_mul_of_nonneg_left hscalar' hAlam
    _ ≤ 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * S := hscale
end Auto.aux_caseTwo
