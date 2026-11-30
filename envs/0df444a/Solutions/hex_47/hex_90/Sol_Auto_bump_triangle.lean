-- Prove2me | solution 1 for Auto.bump_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:49.332217+00:00
-- url     : https://prove2.me/submissions/d209c8c2-804d-4452-8b90-137759765fdf

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_53.hex_b5.Thm_Auto_aux_bumpTriangleReal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (α₀ α₁ α₂ x : EuclideanSpace ℝ (Fin 2))
    (c₀ c₁ n₀ n₁ s₀ s₁ : ℝ)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hα₂ : α₂ = c₀ • α₀ + c₁ • α₁) :
    scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
        scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁) ≤
      C_bumpTriangle c₀ c₁ n₀ n₁ *
        (scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
            scaledBracketBumpReal n₁ s₁ (inner ℝ x α₂) +
          scaledBracketBumpReal n₀ s₀ (inner ℝ x α₂) *
            scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁)) := by
  have hw : inner ℝ x α₂ = c₀ * inner ℝ x α₀ + c₁ * inner ℝ x α₁ := by
    rw [hα₂, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact aux_bumpTriangleReal hn₀ hn₁ hc₀ hc₁ hs₀ hs₁ hw
end Auto
