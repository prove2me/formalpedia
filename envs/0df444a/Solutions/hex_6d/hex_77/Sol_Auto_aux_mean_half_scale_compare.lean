-- Prove2me | solution 1 for Auto.aux_mean_half_scale_compare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:40:15.785992+00:00
-- url     : https://prove2.me/submissions/32341bd6-374c-4c77-ad2d-f85dbdd10c32

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_17.hex_d7.Thm_Auto_aux_scaledBracketBump_scale_le
public import Theorems.hex_91.hex_c6.Thm_Auto_aux_mean_min_double

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {lambdaMinus lambdaPlus x y : ℝ}
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hhalf : lambdaPlus = 2 * lambdaMinus) :
    min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
        (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x) ≤
      4 * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
        (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
  have hscale : lambdaMinus ≤ lambdaPlus := by rw [hhalf]; nlinarith
  have hAt : lambdaPlus ≤ 2 * lambdaMinus := by rw [hhalf]
  have hbracket (z : ℝ) :
      scaledBracketBump N lambdaMinus z ≤ 2 * scaledBracketBump N lambdaPlus z :=
    aux_scaledBracketBump_scale_le N hlambdaMinus hlambdaPlus hscale (by norm_num) hAt
  have hbracketSum :
      scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x ≤
        2 * (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
    calc
      scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x ≤
          2 * scaledBracketBump N lambdaPlus (x + y) + 2 * scaledBracketBump N lambdaPlus x :=
        add_le_add (hbracket (x + y)) (hbracket x)
      _ = 2 * (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by ring
  have hphase : 2 * Real.pi * lambdaMinus⁻¹ * |y| =
      2 * (2 * Real.pi * lambdaPlus⁻¹ * |y|) := by
    rw [hhalf]
    field_simp [hlambdaMinus.ne']
  let z : ℝ := 2 * Real.pi * lambdaPlus⁻¹ * |y|
  have hmin : min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) ≤ 2 * min 1 z := by
    rw [hphase]
    exact aux_mean_min_double z
  have hsumNonneg :
      0 ≤ scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x := by
    apply add_nonneg <;> exact aux_scaledBracketBump_nonneg N hlambdaPlus _
  have hminNonneg : 0 ≤ min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) := by
    exact le_min (by norm_num) (by positivity)
  calc
    min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
        (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x) ≤
        min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
          (2 * (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x)) :=
      mul_le_mul_of_nonneg_left hbracketSum hminNonneg
    _ ≤ (2 * min 1 z) *
          (2 * (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x)) :=
      mul_le_mul_of_nonneg_right hmin (mul_nonneg (by norm_num) hsumNonneg)
    _ = 4 * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
        (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
      dsimp [z]
      ring
end Auto
