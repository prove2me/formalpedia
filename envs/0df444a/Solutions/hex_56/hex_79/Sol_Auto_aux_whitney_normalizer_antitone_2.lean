-- Prove2me | solution 2 for Auto.aux_whitney_normalizer_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:43.796277+00:00
-- url     : https://prove2.me/submissions/bd5b2bf3-a4ff-4f9f-a985-5d4cf0aebb66

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n J K : ℕ} (hn : 2 ≤ n)
    (hK : 0 < K) (hKJ : K ≤ J) :
    min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) ≤
      min 1 (Real.rpow (K : ℝ)
        (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) := by
  apply min_le_min_left
  apply Real.rpow_le_rpow_of_nonpos
  · exact_mod_cast hK
  · exact_mod_cast hKJ
  · have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : 2 - (n : ℝ) ≤ 0 := by linarith
    have hpow : (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) =
        Real.rpow 2 (2 - (n : ℝ)) := by
      rw [← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    rw [hpow]
    have hle : Real.rpow 2 (2 - (n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hbase
    linarith
end Auto
