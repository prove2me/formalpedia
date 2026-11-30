-- Prove2me | solution 1 for Auto.orthogonalDecay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:45.977362+00:00
-- url     : https://prove2.me/submissions/6dddc418-34d9-40aa-b90e-be1e29466aae

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bb.hex_d7.Thm_Auto_aux_orthogonalDomination_transverse_pos
public import Theorems.hex_36.hex_47.Thm_Auto_orthogonalDomination
public import Theorems.hex_64.hex_82.Thm_Auto_aux_orthogonalDecay_from_domination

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
    (α₀ α₁ x : EuclideanSpace ℝ (Fin 2))
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1)
    (hlin : LinearIndependent ℝ ![α₀, α₁])
    (n₀ n₁ s₀ s₁ : ℝ) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
        scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁) ≤
      C_orthogonalDecay α₀ α₁ n₀ n₁ *
        (scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
            scaledBracketBumpReal n₁ s₁
              (inner ℝ x
                ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₀)) +
          scaledBracketBumpReal n₀ s₀
              (inner ℝ x
                ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)) *
            scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁)) := by
  let A : ℝ := 2 * |inner ℝ α₀
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹
  have htransverse : 0 < |inner ℝ α₀
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)| :=
    aux_orthogonalDomination_transverse_pos
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation α₀ α₁ hα₀ hα₁ hlin
  have hbound : |inner ℝ α₀
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)| ≤ 1 := by
    calc
      |inner ℝ α₀
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)| ≤
          ‖α₀‖ * ‖(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁‖ :=
        abs_real_inner_le_norm α₀
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)
      _ = 1 := by
        rw [hα₀,
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation.norm_map,
          hα₁]
        norm_num
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hAone : 1 ≤ A := by
    dsimp [A]
    have hinv : 1 ≤ |inner ℝ α₀
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹ :=
      (one_le_inv₀ htransverse).mpr hbound
    nlinarith
  have hdom := orthogonalDomination α₀ α₁ x hα₀ hα₁ hlin
  simpa only [C_orthogonalDecay, A] using
    aux_orthogonalDecay_from_domination hA hAone hn₀ hn₁ hs₀ hs₁ hdom
end Auto
