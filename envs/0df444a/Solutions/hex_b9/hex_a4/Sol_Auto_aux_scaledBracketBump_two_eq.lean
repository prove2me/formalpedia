-- Prove2me | solution 1 for Auto.aux_scaledBracketBump_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:22.334133+00:00
-- url     : https://prove2.me/submissions/0d180237-2e90-4c51-9c81-3bfb1d0594a3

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
theorem _root_.solution {t x : ℝ} (ht : 0 < t) :
    scaledBracketBump 2 t x = t / (t + |x|) ^ 2 := by
  unfold scaledBracketBump
  have htne : t ≠ 0 := ne_of_gt ht
  have hsumne : t + |x| ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg ht (abs_nonneg x))
  have hinnerne : 1 + t⁻¹ * |x| ≠ 0 := ne_of_gt (by positivity)
  rw [abs_mul, abs_inv, abs_of_pos ht]
  field_simp [htne, hsumne, hinnerne]
end Auto
