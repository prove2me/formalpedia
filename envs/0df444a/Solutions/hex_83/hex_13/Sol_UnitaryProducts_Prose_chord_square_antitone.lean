-- Prove2me | solution 1 for UnitaryProducts.Prose.chord_square_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:29.013795+00:00
-- url     : https://prove2.me/submissions/e4867912-fec6-41b4-b7ca-a4291049f9e7

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_f0.hex_5b.Thm_UnitaryProducts_Prose_sin_sq_half_le_sin_sq_half

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {u φ ψ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ π) :
    1 - 4 * u * (1 - u) * Real.sin (ψ / 2) ^ 2 ≤
      1 - 4 * u * (1 - u) * Real.sin (φ / 2) ^ 2 := by
  have hs := sin_sq_half_le_sin_sq_half hφ hφψ hψ
  have hm : 0 ≤ 4 * u * (1 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2)
  linarith [mul_le_mul_of_nonneg_left hs hm]
end UnitaryProducts.Prose
