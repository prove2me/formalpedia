-- Prove2me | solution 1 for Auto.aux_dyadic_gaussian_pair_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:02.427429+00:00
-- url     : https://prove2.me/submissions/602a7a15-4012-427d-a978-911ea005d4c6

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product
public import Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) := by
  let f₀ : ℕ → ℝ := fun a =>
    Real.rpow 2 (-(((a : ℕ) : ℝ) / 2)) *
      gaussianRescale ((2 : ℝ) ^ a * p 0 j) (W u v).1
  let f₁ : ℕ → ℝ := fun a =>
    Real.rpow 2 (-(((a : ℕ) : ℝ) / 2)) *
      gaussianRescale ((2 : ℝ) ^ a * p 1 j) (W u v).2
  have hp₀ : 0 < p 0 j := aux_spacedSequence_pos (hp 0) j
  have hp₁ : 0 < p 1 j := aux_spacedSequence_pos (hp 1) j
  have hhalf (a : ℕ) : (1 - (3 / 2 : ℝ)) * (a : ℝ) = -((a : ℝ) / 2) := by
    ring
  have hf₀ : Summable f₀ := by
    simpa [f₀, hhalf] using
      aux_gaussianDomination_weight_summable (3 / 2 : ℝ) (p 0 j) (W u v).1
        (by norm_num) hp₀
  have hf₁ : Summable f₁ := by
    simpa [f₁, hhalf] using
      aux_gaussianDomination_weight_summable (3 / 2 : ℝ) (p 1 j) (W u v).2
        (by norm_num) hp₁
  have hf₀nonneg (a : ℕ) : 0 ≤ f₀ a := by
    dsimp [f₀]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hp₀) _)
  have hf₁nonneg (a : ℕ) : 0 ≤ f₁ a := by
    dsimp [f₁]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hp₁) _)
  have hprod := aux_summable_finTwo_product hf₀nonneg hf₁nonneg hf₀ hf₁
  convert hprod using 1
  funext m
  have hweight :
      aux_gaussianDominationWeight m =
        Real.rpow 2 (-(((m 0 : ℕ) : ℝ) / 2)) *
          Real.rpow 2 (-(((m 1 : ℕ) : ℝ) / 2)) := by
    unfold aux_gaussianDominationWeight aux_natPairWeight
    calc
      Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 2) =
          Real.rpow 2 (-(((m 0 : ℕ) : ℝ) / 2) +
            -(((m 1 : ℕ) : ℝ) / 2)) := by
        congr 1
        push_cast
        ring
      _ = _ := Real.rpow_add (by norm_num) _ _
  rw [hweight]
  simp only [aux_dominatingGaussianTerm, twoDimensionalGaussian]
  dsimp [f₀, f₁]
  ring
end Auto
