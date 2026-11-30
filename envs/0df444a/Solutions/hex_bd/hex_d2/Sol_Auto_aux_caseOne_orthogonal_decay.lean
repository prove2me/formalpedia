-- Prove2me | solution 1 for Auto.aux_caseOne_orthogonal_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:08.976677+00:00
-- url     : https://prove2.me/submissions/79de0edf-ca4e-471e-be54-411a7072b7a2

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_1f.hex_98.Thm_Auto_aux_caseOne_orthogonal_dichotomy
public import Theorems.hex_64.hex_82.Thm_Auto_aux_orthogonalDecay_from_domination
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (x y lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBumpReal (3 / 2 : ℝ) lam y *
      scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2) ≤
      8 *
        (scaledBracketBumpReal (3 / 2 : ℝ) lam y *
            scaledBracketBumpReal (3 / 2 : ℝ) t x +
          scaledBracketBumpReal (3 / 2 : ℝ) lam ((x + y) / Real.sqrt 2) *
            scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2)) := by
  have hraw := aux_orthogonalDecay_from_domination
    (A := (3 : ℝ)) (n₀ := (3 / 2 : ℝ)) (n₁ := (3 / 2 : ℝ))
    (s₀ := lam) (s₁ := t) (u₀ := y) (u₁ := (-x + y) / Real.sqrt 2)
    (p₀ := x) (p₁ := (x + y) / Real.sqrt 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam ht
    (aux_caseOne_orthogonal_dichotomy x y)
  have hcoef : max (Real.rpow 3 (3 / 2 : ℝ)) (Real.rpow 3 (3 / 2 : ℝ)) ≤ 8 := by
    rw [max_self]
    have hthree : Real.rpow 3 (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
      calc
        Real.rpow 3 (3 / 2 : ℝ) = Real.rpow 3 (1 + 1 / 2 : ℝ) := by congr 1; ring
        _ = Real.rpow 3 1 * Real.rpow 3 (1 / 2 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
        _ = 3 * Real.sqrt 3 := by
          have hone : Real.rpow 3 (1 : ℝ) = 3 := by norm_num
          have hhalf : Real.rpow 3 (1 / 2 : ℝ) = Real.sqrt 3 :=
            (Real.sqrt_eq_rpow 3).symm
          rw [hone, hhalf]
    rw [hthree]
    have hsqrt3 : Real.sqrt (3 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
    nlinarith
  have hnonneg : 0 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) lam y *
          scaledBracketBumpReal (3 / 2 : ℝ) t x +
        scaledBracketBumpReal (3 / 2 : ℝ) lam ((x + y) / Real.sqrt 2) *
          scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2) := by
    apply add_nonneg <;> apply mul_nonneg <;>
      apply aux_scaledBracketBumpReal_nonneg <;> assumption
  exact hraw.trans (mul_le_mul_of_nonneg_right hcoef hnonneg)
end Auto
