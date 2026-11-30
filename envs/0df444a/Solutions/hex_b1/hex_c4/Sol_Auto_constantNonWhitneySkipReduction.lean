-- Prove2me | solution 1 for Auto.constantNonWhitneySkipReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:12:55.841621+00:00
-- url     : https://prove2.me/submissions/ce367897-af52-4218-abfb-8cc203887274

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_c4.hex_4c.Thm_Auto_constantNonWhitneyReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (_hn : 2 ≤ n) :
    C_inductPositiveTermsReductionNonWhitneySkip n <
      (8 / 9 : ℝ) * (2 : ℝ) ^ 542 := by
  have hbeta : 1 - Real.rpow 2 (2 - (n : ℝ)) ≤ 1 := by
    have hnonneg : 0 ≤ Real.rpow 2 (2 - (n : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    linarith
  have hfactor_le : Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) ≤ 2 := by
    calc
      Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) ≤ Real.rpow 2 1 :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hbeta
      _ = 2 := by norm_num
  have hfactor_pos : 0 < Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  unfold C_inductPositiveTermsReductionNonWhitneySkip
  calc
    Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
        C_inductPositiveTermsReductionNonWhitney <
      Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
        ((8 / 9 : ℝ) * (2 : ℝ) ^ 541) :=
      mul_lt_mul_of_pos_left constantNonWhitneyReduction hfactor_pos
    _ ≤ 2 * ((8 / 9 : ℝ) * (2 : ℝ) ^ 541) :=
      mul_le_mul_of_nonneg_right hfactor_le (by positivity)
    _ = (8 / 9 : ℝ) * (2 : ℝ) ^ 542 := by
      calc
        2 * ((8 / 9 : ℝ) * (2 : ℝ) ^ 541) =
            (8 / 9 : ℝ) * (2 * (2 : ℝ) ^ 541) := by ac_rfl
        _ = (8 / 9 : ℝ) * ((2 : ℝ) ^ 1 * (2 : ℝ) ^ 541) := by
          congr 1
          congr 1
          norm_num
        _ = (8 / 9 : ℝ) * (2 : ℝ) ^ (1 + 541) := by
          rw [pow_add]
        _ = (8 / 9 : ℝ) * (2 : ℝ) ^ 542 := by norm_num
end Auto
