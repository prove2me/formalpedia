-- Prove2me | solution 1 for Auto.aux_betterInduction.base_one_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:04.650143+00:00
-- url     : https://prove2.me/submissions/84e7a4a4-5cb1-4adf-a9cb-8aea1f726d93

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_67.hex_b5.Thm_Auto_aux_betterInduction_A_nonneg
public import Theorems.hex_61.hex_e1.Thm_Auto_aux_betterInduction_c_better_eq
public import Theorems.hex_0e.hex_45.Thm_Auto_aux_betterInduction_sqrt_two_sq
public import Theorems.hex_81.hex_5c.Thm_Auto_aux_betterInduction_coefficient_le_A_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_betterInduction
namespace Auto.aux_betterInduction
theorem _root_.solution (k : ℕ) :
    (2 : ℝ) + (k : ℝ) * (2 : ℝ) ^ (10 : ℕ) *
        C_inductPositiveTermsImplyIncreaseData * ((k + 3 : ℕ) : ℝ) ≤
      C_betterInduction k := by
  rw [c_better_eq]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk3 : 0 ≤ ((k + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hmain :
      (k : ℝ) * (2 : ℝ) ^ (10 : ℕ) *
          C_inductPositiveTermsImplyIncreaseData * ((k + 3 : ℕ) : ℝ) ≤
        (k : ℝ) * ((k + 3 : ℕ) : ℝ) * A ^ (2 : ℕ) := by
    calc
      (k : ℝ) * (2 : ℝ) ^ (10 : ℕ) *
          C_inductPositiveTermsImplyIncreaseData * ((k + 3 : ℕ) : ℝ) =
        ((k : ℝ) * ((k + 3 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (10 : ℕ) * C_inductPositiveTermsImplyIncreaseData) := by
          ring
      _ ≤ ((k : ℝ) * ((k + 3 : ℕ) : ℝ)) * A ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left coefficient_le_A_sq (mul_nonneg hk hk3)
  have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by norm_num
  have hcast3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by norm_num
  have hsqA : 0 ≤ A ^ (2 : ℕ) * ((k : ℝ) + 4) :=
    mul_nonneg (sq_nonneg A) (by linarith)
  have hcross : 0 ≤ A * Real.sqrt 2 * ((k : ℝ) + 2) :=
    mul_nonneg (mul_nonneg A_nonneg hs) (by linarith)
  rw [hcast2] at ⊢
  rw [hcast3] at hmain
  nlinarith [sqrt_two_sq]
end Auto.aux_betterInduction
