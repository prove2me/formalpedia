-- Prove2me | solution 1 for Auto.aux_mainAuxOne_normalizer_mul_variation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:33.454293+00:00
-- url     : https://prove2.me/submissions/7b231a0d-70e8-49ea-baa3-395b0dc5399d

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
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n)
    (J : ℕ) (hJ : 0 < J) :
    ENNReal.ofReal (min 1
      (Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))) *
      ENNReal.ofReal ((J : ℝ) ^ variationExponent n) = 1 := by
  have hJone : 1 ≤ (J : ℝ) := by
    exact_mod_cast (show 1 ≤ J by omega)
  have hJpos : 0 < (J : ℝ) := lt_of_lt_of_le zero_lt_one hJone
  have hpow : (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) =
      (2 : ℝ) ^ (-(n : ℝ) + 2) := by
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hvar : 0 ≤ variationExponent n := by
    unfold variationExponent
    rw [← hpow]
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnonpos : (-(n : ℝ) + 2) ≤ 0 := by linarith
    have hsmall : (2 : ℝ) ^ (-(n : ℝ) + 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hnonpos
    linarith
  have hweight : min 1
      (Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) =
      (J : ℝ) ^ (-variationExponent n) := by
    rw [hpow]
    have hexp : -1 + (2 : ℝ) ^ (-(n : ℝ) + 2) = -variationExponent n := by
      unfold variationExponent
      ring
    rw [hexp]
    exact min_eq_right
      (Real.rpow_le_one_of_one_le_of_nonpos hJone (neg_nonpos.mpr hvar))
  rw [hweight, ← ENNReal.ofReal_mul (Real.rpow_nonneg hJpos.le _)]
  rw [← Real.rpow_add hJpos]
  ring_nf
  simp
end Auto
