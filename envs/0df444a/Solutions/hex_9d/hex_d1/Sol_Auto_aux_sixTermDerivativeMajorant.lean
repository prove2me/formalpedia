-- Prove2me | solution 1 for Auto.aux_sixTermDerivativeMajorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:17:55.175353+00:00
-- url     : https://prove2.me/submissions/17634610-8aad-45f2-9829-bfb8494e39b7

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
theorem _root_.solution {X c d g S r₀ r₁ : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hS : 0 ≤ S) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hX : X ≤ 4 * c * d * S) :
    X + g * r₀ + g * r₁ ≤ (4 * c * d + g) * (S + r₀ + r₁) := by
  have hcd : 0 ≤ 4 * c * d := by positivity
  have hextra : 0 ≤ 4 * c * d * r₀ + 4 * c * d * r₁ + g * S := by positivity
  calc
    X + g * r₀ + g * r₁ ≤ 4 * c * d * S + g * r₀ + g * r₁ := by
      linarith
    _ ≤ (4 * c * d * S + g * r₀ + g * r₁) +
        (4 * c * d * r₀ + 4 * c * d * r₁ + g * S) :=
      le_add_of_nonneg_right hextra
    _ = (4 * c * d + g) * (S + r₀ + r₁) := by ring
end Auto
