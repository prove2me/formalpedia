-- Prove2me | solution 1 for Auto.aux_twoBump_denominator_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:09.260248+00:00
-- url     : https://prove2.me/submissions/f09962a4-c4f2-41e2-8c73-de46e4acbea1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {A B r n D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hn : 1 ≤ n) (hD : 0 ≤ D) (hDle : D ≤ A + r * B) :
    D ^ n ≤ 2 ^ (n - 1) * (A ^ n + r * B ^ n) := by
  calc
    D ^ n ≤ (A + r * B) ^ n := Real.rpow_le_rpow hD hDle (by linarith)
    _ ≤ 2 ^ (n - 1) * (A ^ n + (r * B) ^ n) := by
      have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow
        ⟨A, hA⟩ ⟨r * B, mul_nonneg hr.le hB⟩ hn
      exact_mod_cast hnn
    _ = 2 ^ (n - 1) * (A ^ n + r ^ n * B ^ n) := by
      rw [Real.mul_rpow hr.le hB]
    _ ≤ 2 ^ (n - 1) * (A ^ n + r * B ^ n) := by
      apply mul_le_mul_of_nonneg_left
      · apply add_le_add_right
        apply mul_le_mul_of_nonneg_right
        · simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hr hr1 hn
        · exact Real.rpow_nonneg hB n
      · exact Real.rpow_nonneg (by norm_num) _
end Auto
