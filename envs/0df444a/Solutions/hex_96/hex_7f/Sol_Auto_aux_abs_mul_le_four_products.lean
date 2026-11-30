-- Prove2me | solution 1 for Auto.aux_abs_mul_le_four_products
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:16:26.420866+00:00
-- url     : https://prove2.me/submissions/b74ba576-ccb6-4467-8b58-f639aa7b9284

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {f g A u₀ u₁ v₀ v₁ : ℝ}
    (hA : 0 ≤ A) (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (hf : |f| ≤ A * (u₀ + u₁)) (hg : |g| ≤ A * (v₀ + v₁)) :
    |f * g| ≤ A ^ 2 * (u₀ * v₀ + u₀ * v₁ + u₁ * v₀ + u₁ * v₁) := by
  have hu : 0 ≤ u₀ + u₁ := add_nonneg hu₀ hu₁
  have hv : 0 ≤ v₀ + v₁ := add_nonneg hv₀ hv₁
  calc
    |f * g| = |f| * |g| := abs_mul _ _
    _ ≤ (A * (u₀ + u₁)) * (A * (v₀ + v₁)) :=
      mul_le_mul hf hg (abs_nonneg _) (mul_nonneg hA hu)
    _ = A ^ 2 * (u₀ * v₀ + u₀ * v₁ + u₁ * v₀ + u₁ * v₁) := by ring
end Auto
