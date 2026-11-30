-- Prove2me | solution 1 for Auto.aux_gaussianDominationWeight_secondMoment_le_two_pow_ten
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:56.753044+00:00
-- url     : https://prove2.me/submissions/e3978aa6-9a0a-47db-b47b-0d83df973e16

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product
public import Theorems.hex_dd.hex_d2.Thm_Auto_aux_gaussianWeightMoment_finTwo_tsum_product
public import Theorems.hex_4b.hex_84.Thm_Auto_aux_gaussianWeightMoment_square_summable
public import Theorems.hex_dd.hex_07.Thm_Auto_aux_gaussianWeightMoment_square_tsum
public import Theorems.hex_6d.hex_26.Thm_Auto_aux_gaussianWeightMoment_half_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    (∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
      (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) ≤ (2 : ℝ) ^ (10 : ℕ) := by
  let q : ℝ := Real.rpow 2 (-(1 / 2 : ℝ))
  let r : ℝ := 17 / 24
  let f₀ : ℕ → ℝ := fun a => r ^ a
  let f₂ : ℕ → ℝ := fun a => ((a : ℝ) + 1) ^ (2 : ℕ) * r ^ a
  have hrnonneg : 0 ≤ r := by dsimp [r]; norm_num
  have hrlt : ‖r‖ < 1 := by dsimp [r]; norm_num [Real.norm_eq_abs]
  have hf₀ : Summable f₀ := by
    dsimp [f₀]
    exact summable_geometric_of_norm_lt_one hrlt
  have hf₂ : Summable f₂ := by
    dsimp [f₂, r]
    exact aux_gaussianWeightMoment_square_summable
  have hf₀nonneg (a : ℕ) : 0 ≤ f₀ a := by
    exact pow_nonneg hrnonneg a
  have hf₂nonneg (a : ℕ) : 0 ≤ f₂ a := by
    exact mul_nonneg (sq_nonneg _) (pow_nonneg hrnonneg a)
  have hprod : Summable (fun m : Fin 2 → ℕ =>
      2 * (f₂ (m 0) * f₀ (m 1) + f₀ (m 0) * f₂ (m 1))) := by
    exact Summable.mul_left 2
      ((aux_summable_finTwo_product hf₂nonneg hf₀nonneg hf₂ hf₀).add
        (aux_summable_finTwo_product hf₀nonneg hf₂nonneg hf₀ hf₂))
  have hmajorantPoint (m : Fin 2 → ℕ) :
      r ^ (m 0 + m 1) * (1 + ((m 0 + m 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤
        2 * (f₂ (m 0) * f₀ (m 1) + f₀ (m 0) * f₂ (m 1)) := by
    have hpow : r ^ (m 0 + m 1) = r ^ (m 0) * r ^ (m 1) := by
      rw [pow_add]
    have hsq : (1 + ((m 0 + m 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤
        2 * (((m 0 : ℝ) + 1) ^ (2 : ℕ)) +
          2 * (((m 1 : ℝ) + 1) ^ (2 : ℕ)) := by
      push_cast
      have hb : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
      nlinarith [sq_nonneg ((m 0 : ℝ) + 1 - (m 1 : ℝ))]
    rw [hpow]
    dsimp [f₀, f₂]
    calc
      r ^ m 0 * r ^ m 1 * (1 + ((m 0 + m 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤
          r ^ m 0 * r ^ m 1 *
            (2 * (((m 0 : ℝ) + 1) ^ (2 : ℕ)) +
              2 * (((m 1 : ℝ) + 1) ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (pow_nonneg hrnonneg _) (pow_nonneg hrnonneg _))
      _ = 2 * ((((m 0 : ℝ) + 1) ^ (2 : ℕ) * r ^ m 0) * r ^ m 1 +
          r ^ m 0 * (((m 1 : ℝ) + 1) ^ (2 : ℕ) * r ^ m 1)) := by ring
  have hmajorant : Summable (fun m : Fin 2 → ℕ =>
      r ^ (m 0 + m 1) * (1 + ((m 0 + m 1 : ℕ) : ℝ)) ^ (2 : ℕ)) :=
    Summable.of_nonneg_of_le (fun m => by
      exact mul_nonneg (pow_nonneg hrnonneg _) (sq_nonneg _)) hmajorantPoint hprod
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqle : q ≤ r := by
    dsimp [q, r]
    exact aux_gaussianWeightMoment_half_le
  have hterm (a : ℕ) : q ^ a = Real.rpow 2 (-((a : ℝ) / 2)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hweight (m : Fin 2 → ℕ) :
      aux_gaussianDominationWeight m = q ^ (m 0 + m 1) := by
    unfold aux_gaussianDominationWeight aux_natPairWeight
    convert (hterm (m 0 + m 1)).symm using 1
    congr 1
    ring
  have hpoint (m : Fin 2 → ℕ) :
      aux_gaussianDominationWeight m *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ) ≤
        r ^ (m 0 + m 1) *
          (1 + ((m 0 + m 1 : ℕ) : ℝ)) ^ (2 : ℕ) := by
    rw [hweight]
    simp only [aux_natPairWeight]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hqnonneg hqle _)
      (sq_nonneg _)
  have hsum := Summable.tsum_le_tsum hpoint
    (Summable.of_nonneg_of_le (fun m => by
      exact mul_nonneg (aux_gaussianDominationWeight_nonneg m) (sq_nonneg _))
      hpoint hmajorant)
    hmajorant
  have h₀ : (∑' a : ℕ, f₀ a) = 24 / 7 := by
    dsimp [f₀, r]
    have hr : ‖(17 / 24 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
    rw [tsum_geometric_of_norm_lt_one hr]
    norm_num
  have h₂ : (∑' a : ℕ, f₂ a) = 23616 / 343 := by
    dsimp [f₂, r]
    exact aux_gaussianWeightMoment_square_tsum
  have hproduct₂₀ := aux_gaussianWeightMoment_finTwo_tsum_product
    hf₂nonneg hf₀nonneg hf₂ hf₀
  have hproduct₀₂ := aux_gaussianWeightMoment_finTwo_tsum_product
    hf₀nonneg hf₂nonneg hf₀ hf₂
  calc
    (∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
        (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) ≤
        ∑' m : Fin 2 → ℕ, r ^ (m 0 + m 1) *
          (1 + ((m 0 + m 1 : ℕ) : ℝ)) ^ (2 : ℕ) := hsum
    _ ≤ ∑' m : Fin 2 → ℕ,
        2 * (f₂ (m 0) * f₀ (m 1) + f₀ (m 0) * f₂ (m 1)) :=
      Summable.tsum_le_tsum hmajorantPoint hmajorant hprod
    _ = 2 * ((∑' m : Fin 2 → ℕ, f₂ (m 0) * f₀ (m 1)) +
        ∑' m : Fin 2 → ℕ, f₀ (m 0) * f₂ (m 1)) := by
      rw [tsum_mul_left]
      rw [Summable.tsum_add
        (aux_summable_finTwo_product hf₂nonneg hf₀nonneg hf₂ hf₀)
        (aux_summable_finTwo_product hf₀nonneg hf₂nonneg hf₀ hf₂)]
    _ = 2 * ((∑' a : ℕ, f₂ a) * (∑' a : ℕ, f₀ a) +
        (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₂ a)) := by
      rw [← hproduct₂₀, ← hproduct₀₂]
    _ ≤ (2 : ℝ) ^ (10 : ℕ) := by
      rw [h₀, h₂]
      norm_num
end Auto
