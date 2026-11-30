-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_weighted_kernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:34:04.196772+00:00
-- url     : https://prove2.me/submissions/0b4b4fb2-b065-413b-a9f5-3d64796a7e0f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_37.hex_09.Thm_Auto_aux_caseThree_scratch_caseThree_continuous_scaledBracketBump
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution
    (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane) (lam : ℝ)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) := by
  let t₀ : ℝ := q.1 0 j
  let t₁ : ℝ := q.1 1 j
  have ht₀ : 0 < t₀ := by simpa [t₀] using (hq₀ j).1
  have ht₁ : 0 < t₁ := by simpa [t₁] using (hq₁ j).1
  have hlamInt : Integrable (fun p : ℝ => scaledBracketBump 2 lam p) := by
    convert aux_integrable_scaledBracketBumpReal 2 lam (by norm_num) hlam using 1
    funext p
    rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  have harg₀ : Continuous (fun p : ℝ => (W q.2 (v.1 - p, v.2 - p)).1) := by
    unfold W
    split <;> fun_prop
  have harg₁ : Continuous (fun p : ℝ => (W q.2 (v.1 - p, v.2 - p)).2) := by
    unfold W
    split <;> fun_prop
  have hBracketCont : Continuous (fun p : ℝ =>
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) := by
    unfold aux_kernelBracketProduct
    exact ((scratch_caseThree_continuous_scaledBracketBump 2 t₀).comp harg₀).mul
      ((scratch_caseThree_continuous_scaledBracketBump 2 t₁).comp harg₁)
  have hBracketNonneg (p : ℝ) :
      0 ≤ aux_kernelBracketProduct q j (v.1 - p, v.2 - p) := by
    unfold aux_kernelBracketProduct
    exact mul_nonneg
      (aux_scaledBracketBump_nonneg 2 ht₀ _)
      (aux_scaledBracketBump_nonneg 2 ht₁ _)
  have hBracketBound (p : ℝ) :
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p) ≤ t₀⁻¹ * t₁⁻¹ := by
    unfold aux_kernelBracketProduct
    calc
      scaledBracketBump 2 t₀ (W q.2 (v.1 - p, v.2 - p)).1 *
          scaledBracketBump 2 t₁ (W q.2 (v.1 - p, v.2 - p)).2 ≤
          t₀⁻¹ * scaledBracketBump 2 t₁ (W q.2 (v.1 - p, v.2 - p)).2 :=
        mul_le_mul_of_nonneg_right
          (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv ht₀)
          (aux_scaledBracketBump_nonneg 2 ht₁ _)
      _ ≤ t₀⁻¹ * t₁⁻¹ :=
        mul_le_mul_of_nonneg_left
          (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv ht₁)
          (inv_nonneg.mpr ht₀.le)
  refine hlamInt.mul_bdd (c := t₀⁻¹ * t₁⁻¹) hBracketCont.aestronglyMeasurable ?_
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_of_nonneg (hBracketNonneg p)]
  exact hBracketBound p
end Auto.aux_caseThree
