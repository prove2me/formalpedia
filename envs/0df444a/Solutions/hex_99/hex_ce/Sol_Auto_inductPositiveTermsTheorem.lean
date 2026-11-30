-- Prove2me | solution 1 for Auto.inductPositiveTermsTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:51:19.33255+00:00
-- url     : https://prove2.me/submissions/e0a44289-52c2-45f2-b9bb-b6b8c824006f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_2c.hex_aa.Thm_Auto_aux_inductPositiveTerms_mono
public import Theorems.hex_2f.hex_d8.Thm_Auto_inductPositiveTermsByInduction
public import Theorems.hex_2a.hex_7b.Thm_Auto_betterInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    InductPositiveTerms n 2 C_inductPositiveTermsTheorem (by omega) hn
      aux_one_le_C_inductPositiveTermsTheorem := by
  rcases hn.eq_or_lt with rfl | hn
  · have hbase := inductPositiveTermsByInduction 2 2 (by omega) (by omega)
    apply aux_inductPositiveTerms_mono (n := 2) (k := 2)
      (C := C_inductPositiveTermsByInduction 2 (2 - 2))
      (D := C_inductPositiveTermsTheorem) (by omega) (by omega)
      (aux_one_le_C_inductPositiveTermsByInduction 2 (2 - 2))
      aux_one_le_C_inductPositiveTermsTheorem
    · have hproduct :
        C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData =
          ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) ^ (2 : ℕ) := by
        unfold C_inductPositiveTermsImplyIncreaseData
          C_gaussianDominationCombinedCard C_gaussianDominationCombinedDistance
          C_gaussianDominationCombined
        norm_num
      have hrecursive : C_inductPositiveTermsByInduction 2 0 = (4 : ℝ) := by
        norm_num [C_inductPositiveTermsByInduction]
      rw [show C_inductPositiveTermsByInduction 2 (2 - 2) =
        C_inductPositiveTermsByInduction 2 0 by norm_num, hrecursive]
      simp only [C_inductPositiveTermsTheorem]
      rw [hproduct, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      have hlarge : (2 : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) *
          ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) := by
        norm_num
      have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      nlinarith [sq_nonneg ((2 : ℝ) ^ (17 : ℕ) *
        ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) + Real.sqrt 2 - 2)]
    · exact hbase
  · have hbetter2 := betterInduction n 2 (by omega) (by omega)
    convert hbetter2 using 1;
      norm_num [C_betterInduction, C_inductPositiveTermsTheorem]
end Auto
