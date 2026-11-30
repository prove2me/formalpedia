-- Prove2me | solution 1 for Auto.aux_betterInduction.recursive_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:04.182786+00:00
-- url     : https://prove2.me/submissions/93d77ada-6c95-4d0e-af68-76b4708396c4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_67.hex_b5.Thm_Auto_aux_betterInduction_A_nonneg
public import Theorems.hex_61.hex_e1.Thm_Auto_aux_betterInduction_c_better_eq
public import Theorems.hex_ff.hex_a8.Thm_Auto_aux_betterInduction_sqrt_c_better
public import Theorems.hex_0e.hex_45.Thm_Auto_aux_betterInduction_sqrt_two_sq
public import Theorems.hex_61.hex_59.Thm_Auto_aux_betterInduction_A_factor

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
theorem _root_.solution (k : ℕ) {C : ℝ}
    (hC : C ≤ C_betterInduction (k + 1)) :
    (2 : ℝ) + (k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
        Real.sqrt C_gaussianDominationCombined *
        Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) ≤
      C_betterInduction k := by
  rw [c_better_eq]
  have hI0 : 0 ≤ C_inductPositiveTermsImplyIncreaseData :=
    aux_C_inductPositiveTermsImplyIncreaseData_pos.le
  have hmul :
      C_inductPositiveTermsImplyIncreaseData * C ≤
        C_inductPositiveTermsImplyIncreaseData * C_betterInduction (k + 1) :=
    mul_le_mul_of_nonneg_left hC hI0
  have hsqrt :
      Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) ≤
        Real.sqrt C_inductPositiveTermsImplyIncreaseData *
          (A * ((k + 3 : ℕ) : ℝ) + Real.sqrt 2) := by
    calc
      Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) ≤
          Real.sqrt (C_inductPositiveTermsImplyIncreaseData *
            C_betterInduction (k + 1)) :=
        Real.sqrt_le_sqrt hmul
      _ = Real.sqrt C_inductPositiveTermsImplyIncreaseData *
          Real.sqrt (C_betterInduction (k + 1)) :=
        Real.sqrt_mul hI0 _
      _ = Real.sqrt C_inductPositiveTermsImplyIncreaseData *
          (A * ((k + 3 : ℕ) : ℝ) + Real.sqrt 2) := by
        rw [sqrt_c_better]
  have hcoef0 :
      0 ≤ (k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
        Real.sqrt C_gaussianDominationCombined := by
    positivity
  have hmain :
      (k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
          Real.sqrt C_gaussianDominationCombined *
          Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) ≤
        (k : ℝ) * A * (A * ((k + 3 : ℕ) : ℝ) + Real.sqrt 2) := by
    calc
      (k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
          Real.sqrt C_gaussianDominationCombined *
          Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) =
        ((k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
          Real.sqrt C_gaussianDominationCombined) *
          Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) := by ring
      _ ≤ ((k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
          Real.sqrt C_gaussianDominationCombined) *
          (Real.sqrt C_inductPositiveTermsImplyIncreaseData *
            (A * ((k + 3 : ℕ) : ℝ) + Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left hsqrt hcoef0
      _ = (k : ℝ) * A * (A * ((k + 3 : ℕ) : ℝ) + Real.sqrt 2) := by
        rw [A_factor]
        ring
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by norm_num
  have hcast3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by norm_num
  have hsqA : 0 ≤ A ^ (2 : ℕ) * ((k : ℝ) + 4) :=
    mul_nonneg (sq_nonneg A) (by linarith)
  have hcross : 0 ≤ A * Real.sqrt 2 * ((k : ℝ) + 4) :=
    mul_nonneg (mul_nonneg A_nonneg hs) (by linarith)
  rw [hcast2] at ⊢
  rw [hcast3] at hmain
  nlinarith [sqrt_two_sq]
end Auto.aux_betterInduction
