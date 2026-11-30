-- Prove2me | solution 1 for Auto.aux_prismLpExponent_simplex_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:19:04.525722+00:00
-- url     : https://prove2.me/submissions/6b192253-83e0-4cd4-89b5-67be4c756754

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_00.hex_63.Thm_Auto_aux_prismLpExponent_eq
public import Theorems.hex_41.hex_f6.Thm_Auto_aux_prism_weight_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin (n - k + 1), ((aux_prismLpExponent n k hk hkn i : ℝ)⁻¹) =
      ((2 : ℝ) ^ k)⁻¹ := by
  let m := n - k
  have hfactor (r : ℕ) :
      ((2 : ℝ) ^ (k + r))⁻¹ = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ r)⁻¹ := by
    rw [pow_add, mul_inv_rev]
    ring
  calc
    (∑ i : Fin (n - k + 1), ((aux_prismLpExponent n k hk hkn i : ℝ)⁻¹)) =
        ∑ i : Fin (n - k + 1),
          if i.1 < m then ((2 : ℝ) ^ (k + i.1 + 1))⁻¹ else
            ((2 : ℝ) ^ (k + m))⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [aux_prismLpExponent_eq n k hk hkn i]
      by_cases hi : i.1 < n - k <;> simp [m, hi, Nat.cast_pow]
    _ = ∑ i : Fin (n - k + 1), ((2 : ℝ) ^ k)⁻¹ *
          (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceIte]
        simpa [Nat.add_assoc] using hfactor (i.1 + 1)
      · simp only [hi, ↓reduceIte]
        exact hfactor m
    _ = ((2 : ℝ) ^ k)⁻¹ *
        ∑ i : Fin (n - k + 1),
          (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹) := by
      rw [Finset.mul_sum]
    _ = ((2 : ℝ) ^ k)⁻¹ := by
      dsimp [m]
      rw [aux_prism_weight_sum]
      simp
end Auto
