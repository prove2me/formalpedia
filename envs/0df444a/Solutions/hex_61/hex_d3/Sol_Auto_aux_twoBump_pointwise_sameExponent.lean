-- Prove2me | solution 1 for Auto.aux_twoBump_pointwise_sameExponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:21:22.263274+00:00
-- url     : https://prove2.me/submissions/cfd6a450-9e9a-49b8-9aa2-5982de3a86ba

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5b.hex_a4.Thm_Auto_aux_twoBump_denominator_power
public import Theorems.hex_8b.hex_03.Thm_Auto_aux_twoBump_inverse_denominators

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n s₀ s₁ u v : ℝ)
    (hn : 1 < n) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₀) :
    scaledBracketBumpReal n s₀ u * scaledBracketBumpReal n s₁ v ≤
      2 ^ (n - 1) * scaledBracketBumpReal n s₀ (u + v) *
        (scaledBracketBumpReal n s₀ u + scaledBracketBumpReal n s₁ v) := by
  let r : ℝ := s₀⁻¹ * s₁
  let A : ℝ := 1 + |s₀⁻¹ * u|
  let B : ℝ := 1 + |s₁⁻¹ * v|
  let D : ℝ := 1 + |s₀⁻¹ * (u + v)|
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    calc
      s₀⁻¹ * s₁ ≤ s₀⁻¹ * s₀ :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hs₀.le)
      _ = 1 := inv_mul_cancel₀ hs₀.ne'
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hDle : D ≤ A + r * B := by
    have huv : s₀⁻¹ * (u + v) = s₀⁻¹ * u + r * (s₁⁻¹ * v) := by
      dsimp [r]
      field_simp
    have hrabs : |r * (s₁⁻¹ * v)| = r * |s₁⁻¹ * v| := by
      rw [abs_mul, abs_of_nonneg hr.le]
    dsimp [D, A, B]
    rw [huv]
    calc
      1 + |s₀⁻¹ * u + r * (s₁⁻¹ * v)| ≤
          1 + (|s₀⁻¹ * u| + |r * (s₁⁻¹ * v)|) := by
            gcongr
            exact abs_add_le _ _
      _ = (1 + |s₀⁻¹ * u|) + r * (1 + |s₁⁻¹ * v|) - r := by
            rw [hrabs]
            ring
      _ ≤ (1 + |s₀⁻¹ * u|) + r * (1 + |s₁⁻¹ * v|) := by linarith
  have hpow : D ^ n ≤ 2 ^ (n - 1) * (A ^ n + r * B ^ n) :=
    aux_twoBump_denominator_power hA.le hB.le hr hr1 hn.le hD.le hDle
  have hinv := aux_twoBump_inverse_denominators hA hB hD hr hpow
  have hsrel : s₁⁻¹ = s₀⁻¹ * r⁻¹ := by
    dsimp [r]
    field_simp
  change (s₀⁻¹ * A ^ (-n)) * (s₁⁻¹ * B ^ (-n)) ≤
    2 ^ (n - 1) * (s₀⁻¹ * D ^ (-n)) *
      (s₀⁻¹ * A ^ (-n) + s₁⁻¹ * B ^ (-n))
  calc
    (s₀⁻¹ * A ^ (-n)) * (s₁⁻¹ * B ^ (-n)) =
        (s₀⁻¹ * s₀⁻¹) * (r⁻¹ * A ^ (-n) * B ^ (-n)) := by
          rw [hsrel]
          ring
    _ ≤ (s₀⁻¹ * s₀⁻¹) *
        (2 ^ (n - 1) * D ^ (-n) * (A ^ (-n) + r⁻¹ * B ^ (-n))) :=
      mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (inv_nonneg.mpr hs₀.le) (inv_nonneg.mpr hs₀.le))
    _ = 2 ^ (n - 1) * (s₀⁻¹ * D ^ (-n)) *
        (s₀⁻¹ * A ^ (-n) + s₁⁻¹ * B ^ (-n)) := by
          rw [hsrel]
          ring
end Auto
