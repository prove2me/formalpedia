-- Prove2me | solution 1 for Auto.aux_whitney_f_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:18.177675+00:00
-- url     : https://prove2.me/submissions/8e6cc691-2e22-40f4-bfee-b8c0ec6af798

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
theorem _root_.solution
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x| ≤
      (2 : ℝ) ^ 9 * C_uniPair * scaledBracketBump 2 t x := by
  have hsmall : 0 < (2 : ℝ) ^ (-5 : ℤ) * t := by positivity
  have hlarge : 0 < (2 : ℝ) ^ (5 : ℤ) * t := by positivity
  have h0 := aux_nonWhitney_windowRescale_decay phi0 hpair.1 hsmall x
  have h1 := aux_nonWhitney_windowRescale_decay phi1 hpair.2.1 hlarge x
  have hscale0 := scaleEstimate x ((2 : ℝ) ^ (-5 : ℤ)) t (by positivity) ht
  have hscale1 := scaleEstimate x ((2 : ℝ) ^ (5 : ℤ)) t (by positivity) ht
  have hmax0 : max ((2 : ℝ) ^ (-5 : ℤ)) ((2 : ℝ) ^ (-5 : ℤ))⁻¹ = 32 := by
    norm_num
  have hmax1 : max ((2 : ℝ) ^ (5 : ℤ)) ((2 : ℝ) ^ (5 : ℤ))⁻¹ = 32 := by
    norm_num
  have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
  have h0' : |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x| ≤
      256 * C_uniPair * scaledBracketBump 2 t x := by
    calc
      |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x| ≤
          8 * C_uniPair * scaledBracketBump 2 ((2 : ℝ) ^ (-5 : ℤ) * t) x := h0
      _ ≤ (8 * C_uniPair) *
          (max ((2 : ℝ) ^ (-5 : ℤ)) ((2 : ℝ) ^ (-5 : ℤ))⁻¹ *
            scaledBracketBump 2 t x) :=
        mul_le_mul_of_nonneg_left hscale0 (mul_nonneg (by positivity) hC)
      _ = 256 * C_uniPair * scaledBracketBump 2 t x := by rw [hmax0]; ring
  have h1' : |aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x| ≤
      256 * C_uniPair * scaledBracketBump 2 t x := by
    calc
      |aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x| ≤
          8 * C_uniPair * scaledBracketBump 2 ((2 : ℝ) ^ (5 : ℤ) * t) x := h1
      _ ≤ (8 * C_uniPair) *
          (max ((2 : ℝ) ^ (5 : ℤ)) ((2 : ℝ) ^ (5 : ℤ))⁻¹ *
            scaledBracketBump 2 t x) :=
        mul_le_mul_of_nonneg_left hscale1 (mul_nonneg (by positivity) hC)
      _ = 256 * C_uniPair * scaledBracketBump 2 t x := by rw [hmax1]; ring
  calc
    |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x| ≤
      |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x| +
        |aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x| := by
          simpa using (abs_sub_le
            (aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x) 0
            (aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x))
    _ ≤ (256 * C_uniPair * scaledBracketBump 2 t x) +
        (256 * C_uniPair * scaledBracketBump 2 t x) := add_le_add h0' h1'
    _ = (2 : ℝ) ^ 9 * C_uniPair * scaledBracketBump 2 t x := by norm_num; ring
end Auto
