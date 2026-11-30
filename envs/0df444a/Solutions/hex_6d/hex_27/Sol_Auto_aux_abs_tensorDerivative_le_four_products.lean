-- Prove2me | solution 1 for Auto.aux_abs_tensorDerivative_le_four_products
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:17:04.822929+00:00
-- url     : https://prove2.me/submissions/628548e9-0f90-4a09-9d4e-6f79c67d7c9b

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
theorem _root_.solution
    {f₀ f₁ d₀ d₁ c d a₀ a₁ b₀ b₁ u₀ u₁ v₀ v₁ : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (hf₀ : |f₀| ≤ 2 * c * (u₀ + u₁))
    (hf₁ : |f₁| ≤ 2 * c * (v₀ + v₁))
    (hd₀ : |d₀| ≤ d * (a₀ * u₀ + a₁ * u₁))
    (hd₁ : |d₁| ≤ d * (b₀ * v₀ + b₁ * v₁)) :
    |d₀ * f₁ + f₀ * d₁| ≤ 4 * c * d *
      ((a₀ + b₀) * u₀ * v₀ + (a₀ + b₁) * u₀ * v₁ +
        (a₁ + b₀) * u₁ * v₀ + (a₁ + b₁) * u₁ * v₁) := by
  have hU : 0 ≤ u₀ + u₁ := add_nonneg hu₀ hu₁
  have hV : 0 ≤ v₀ + v₁ := add_nonneg hv₀ hv₁
  have hA : 0 ≤ a₀ * u₀ + a₁ * u₁ :=
    add_nonneg (mul_nonneg ha₀ hu₀) (mul_nonneg ha₁ hu₁)
  have hB : 0 ≤ b₀ * v₀ + b₁ * v₁ :=
    add_nonneg (mul_nonneg hb₀ hv₀) (mul_nonneg hb₁ hv₁)
  have hfirst : |d₀ * f₁| ≤
      (d * (a₀ * u₀ + a₁ * u₁)) * (2 * c * (v₀ + v₁)) := by
    rw [abs_mul]
    exact mul_le_mul hd₀ hf₁ (abs_nonneg _)
      (mul_nonneg hd hA)
  have hsecond : |f₀ * d₁| ≤
      (2 * c * (u₀ + u₁)) * (d * (b₀ * v₀ + b₁ * v₁)) := by
    rw [abs_mul]
    exact mul_le_mul hf₀ hd₁ (abs_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hc) hU)
  let Q : ℝ :=
    (a₀ + b₀) * u₀ * v₀ + (a₀ + b₁) * u₀ * v₁ +
      (a₁ + b₀) * u₁ * v₀ + (a₁ + b₁) * u₁ * v₁
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg (add_nonneg ha₀ hb₀) hu₀) hv₀)
          (mul_nonneg (mul_nonneg (add_nonneg ha₀ hb₁) hu₀) hv₁))
        (mul_nonneg (mul_nonneg (add_nonneg ha₁ hb₀) hu₁) hv₀))
      (mul_nonneg (mul_nonneg (add_nonneg ha₁ hb₁) hu₁) hv₁)
  calc
    |d₀ * f₁ + f₀ * d₁| ≤ |d₀ * f₁| + |f₀ * d₁| := abs_add_le _ _
    _ ≤ (d * (a₀ * u₀ + a₁ * u₁)) * (2 * c * (v₀ + v₁)) +
        (2 * c * (u₀ + u₁)) * (d * (b₀ * v₀ + b₁ * v₁)) :=
      add_le_add hfirst hsecond
    _ = 2 * c * d * Q := by
      dsimp [Q]
      ring
    _ ≤ 4 * c * d * Q := by
      nlinarith [mul_nonneg (mul_nonneg hc hd) hQ]
end Auto
