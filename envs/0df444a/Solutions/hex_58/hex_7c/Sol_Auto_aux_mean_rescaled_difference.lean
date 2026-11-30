-- Prove2me | solution 1 for Auto.aux_mean_rescaled_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:56:07.855542+00:00
-- url     : https://prove2.me/submissions/a71157bc-a460-470e-89c4-1f1aaac344bc

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_92.hex_a6.Thm_Auto_aux_inverseFourier_comp_mul_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (Q : ℝ → ℂ) (a A : ℝ)
    (ha : 0 < a)
    (hbase : ∀ u v : ℝ,
      ‖FourierTransformInv.fourierInv Q (u + v) -
          FourierTransformInv.fourierInv Q u‖ ≤
        A * min 1 (2 * Real.pi * |v|) *
          (bracketBump (u + v) ^ N + bracketBump u ^ N))
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv (fun xi : ℝ => Q (a * xi)) (x + y) -
        FourierTransformInv.fourierInv (fun xi : ℝ => Q (a * xi)) x‖ ≤
      A * min 1 (2 * Real.pi * a⁻¹ * |y|) *
        (scaledBracketBump N a (x + y) + scaledBracketBump N a x) := by
  have hinv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hbase' := hbase (a⁻¹ * x) (a⁻¹ * y)
  have harg : a⁻¹ * x + a⁻¹ * y = a⁻¹ * (x + y) := by ring
  rw [harg] at hbase'
  have hscale : |a⁻¹ * y| = a⁻¹ * |y| := by
    rw [abs_mul, abs_of_nonneg hinv]
  rw [hscale] at hbase'
  rw [aux_inverseFourier_comp_mul_pos Q a (x + y) ha,
    aux_inverseFourier_comp_mul_pos Q a x ha, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
  calc
    a⁻¹ * ‖FourierTransformInv.fourierInv Q (a⁻¹ * (x + y)) -
        FourierTransformInv.fourierInv Q (a⁻¹ * x)‖ ≤
      a⁻¹ * (A * min 1 (2 * Real.pi * (a⁻¹ * |y|)) *
        (bracketBump (a⁻¹ * (x + y)) ^ N + bracketBump (a⁻¹ * x) ^ N)) :=
      mul_le_mul_of_nonneg_left hbase' hinv
    _ = A * min 1 (2 * Real.pi * a⁻¹ * |y|) *
        (scaledBracketBump N a (x + y) + scaledBracketBump N a x) := by
      simp only [scaledBracketBump, bracketBump]
      ring_nf
end Auto
