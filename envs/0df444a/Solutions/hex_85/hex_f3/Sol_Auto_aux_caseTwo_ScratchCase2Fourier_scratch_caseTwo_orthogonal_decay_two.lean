-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_decay_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:36.486681+00:00
-- url     : https://prove2.me/submissions/567e6681-c34d-49ba-b6f5-27b990182d9a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_80.hex_a3.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_orthogonal_dichotomy
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_64.hex_82.Thm_Auto_aux_orthogonalDecay_from_domination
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
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (x y lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBump 2 lam y *
      scaledBracketBump 2 t ((-x + y) / Real.sqrt 2) ≤
      9 *
        (scaledBracketBump 2 lam y * scaledBracketBump 2 t x +
          scaledBracketBump 2 lam ((x + y) / Real.sqrt 2) *
            scaledBracketBump 2 t ((-x + y) / Real.sqrt 2)) := by
  have hraw := aux_orthogonalDecay_from_domination
    (A := (3 : ℝ)) (n₀ := (2 : ℝ)) (n₁ := (2 : ℝ))
    (s₀ := lam) (s₁ := t) (u₀ := y) (u₁ := (-x + y) / Real.sqrt 2)
    (p₀ := x) (p₁ := (x + y) / Real.sqrt 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam ht
    (scratch_caseTwo_orthogonal_dichotomy x y)
  have hraw' :
      scaledBracketBump 2 lam y *
          scaledBracketBump 2 t ((-x + y) / Real.sqrt 2) ≤
        max (Real.rpow 3 (2 : ℝ)) (Real.rpow 3 (2 : ℝ)) *
          (scaledBracketBump 2 lam y * scaledBracketBump 2 t x +
            scaledBracketBump 2 lam ((x + y) / Real.sqrt 2) *
              scaledBracketBump 2 t ((-x + y) / Real.sqrt 2)) := by
    simpa only [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq] using hraw
  have hcoef : max (Real.rpow 3 (2 : ℝ)) (Real.rpow 3 (2 : ℝ)) ≤ 9 := by
    norm_num [Real.rpow_natCast]
  have hnon : 0 ≤
      scaledBracketBump 2 lam y * scaledBracketBump 2 t x +
        scaledBracketBump 2 lam ((x + y) / Real.sqrt 2) *
          scaledBracketBump 2 t ((-x + y) / Real.sqrt 2) := by
    apply add_nonneg <;> apply mul_nonneg <;>
      first
      | exact aux_scaledBracketBump_nonneg 2 hlam _
      | exact aux_scaledBracketBump_nonneg 2 ht _
  exact hraw'.trans (mul_le_mul_of_nonneg_right hcoef hnon)
end Auto.aux_caseTwo.ScratchCase2Fourier
