-- Prove2me | solution 1 for Auto.aux_leftBumpOne_card_power_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:32.734433+00:00
-- url     : https://prove2.me/submissions/84df5c1f-a029-49c4-8046-a114bb8c1592

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n J K : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (hK : K ≤ J + 1) :
    ENNReal.ofReal ((K : ℝ) ^ variationExponent n) ≤
      2 * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  have hexpNonneg : 0 ≤ variationExponent n := by
    unfold variationExponent
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (2 : ℝ) ^ (-(n : ℝ) + 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith
  have hexpLeOne : variationExponent n ≤ 1 := by
    unfold variationExponent
    have hpow : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) + 2) :=
      Real.rpow_nonneg (by norm_num) _
    linarith
  have hKreal : (K : ℝ) ≤ 2 * J := by
    have hKJ : (K : ℝ) ≤ J + 1 := by exact_mod_cast hK
    have hJreal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have hpow : (K : ℝ) ^ variationExponent n ≤
      2 * (J : ℝ) ^ variationExponent n := by
    calc
      (K : ℝ) ^ variationExponent n ≤ (2 * J : ℝ) ^ variationExponent n :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hKreal hexpNonneg
      _ = (2 : ℝ) ^ variationExponent n * (J : ℝ) ^ variationExponent n :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (J : ℝ) ^ variationExponent n := by
        have htwo : (2 : ℝ) ^ variationExponent n ≤ 2 := by
          calc
            (2 : ℝ) ^ variationExponent n ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpLeOne
            _ = 2 := by norm_num
        gcongr
  calc
    ENNReal.ofReal ((K : ℝ) ^ variationExponent n) ≤
        ENNReal.ofReal (2 * (J : ℝ) ^ variationExponent n) :=
      ENNReal.ofReal_le_ofReal hpow
    _ = 2 * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
end Auto
