-- Prove2me | solution 2 for Auto.aux_leftBumpOne_weighted_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:40.149008+00:00
-- url     : https://prove2.me/submissions/760d3b74-8369-4d45-ba42-757010f593e3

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
theorem _root_.solution
    (u v w C D P X Y : ℝ≥0∞)
    (hu0 : u ≠ 0) (hutop : u ≠ ∞) (hv0 : v ≠ 0) (hvtop : v ≠ ∞)
    (hweight : u⁻¹ ^ ((2 : ℝ)⁻¹) * v⁻¹ ^ ((2 : ℝ)⁻¹) = w)
    (hX : u * X ≤ 2 * C * P) (hY : v * Y ≤ 2 * D * P) :
    8 * X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹) ≤
      16 * w * C ^ ((2 : ℝ)⁻¹) * D ^ ((2 : ℝ)⁻¹) * P := by
  let h : ℝ := (2 : ℝ)⁻¹
  have hh : 0 ≤ h := by dsimp [h]; norm_num
  have huhr0 : u ^ h ≠ 0 := by
    intro hz
    rcases (ENNReal.rpow_eq_zero_iff.mp hz) with hz | hz
    · exact hu0 hz.1
    · exact hutop hz.1
  have huhrtop : u ^ h ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hh hutop
  have hvhr0 : v ^ h ≠ 0 := by
    intro hz
    rcases (ENNReal.rpow_eq_zero_iff.mp hz) with hz | hz
    · exact hv0 hz.1
    · exact hvtop hz.1
  have hvhrtop : v ^ h ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hh hvtop
  have hXroot : (u * X) ^ h ≤ (2 * C * P) ^ h :=
    ENNReal.rpow_le_rpow hX hh
  have hYroot : (v * Y) ^ h ≤ (2 * D * P) ^ h :=
    ENNReal.rpow_le_rpow hY hh
  have hprod : (u * X) ^ h * (v * Y) ^ h ≤
      (2 * C * P) ^ h * (2 * D * P) ^ h :=
    mul_le_mul hXroot hYroot bot_le bot_le
  have hsplitX : X ^ h = u⁻¹ ^ h * (u * X) ^ h := by
    rw [ENNReal.inv_rpow, ENNReal.mul_rpow_of_nonneg _ _ hh]
    rw [← mul_assoc, ENNReal.inv_mul_cancel huhr0 huhrtop, one_mul]
  have hsplitY : Y ^ h = v⁻¹ ^ h * (v * Y) ^ h := by
    rw [ENNReal.inv_rpow, ENNReal.mul_rpow_of_nonneg _ _ hh]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hvhr0 hvhrtop, one_mul]
  have hpowTwo : (2 : ℝ≥0∞) ^ h * 2 ^ h = 2 := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hh hh]
    dsimp [h]
    norm_num
  have hpowP : P ^ h * P ^ h = P := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hh hh]
    dsimp [h]
    norm_num
  calc
    8 * X ^ h * Y ^ h =
        8 * (u⁻¹ ^ h * v⁻¹ ^ h) * ((u * X) ^ h * (v * Y) ^ h) := by
      rw [hsplitX, hsplitY]
      ring
    _ ≤ 8 * (u⁻¹ ^ h * v⁻¹ ^ h) *
        ((2 * C * P) ^ h * (2 * D * P) ^ h) := by
      gcongr
    _ = 16 * w * C ^ h * D ^ h * P := by
      rw [hweight]
      repeat' rw [ENNReal.mul_rpow_of_nonneg _ _ hh]
      calc
        8 * w * (2 ^ h * C ^ h * P ^ h * (2 ^ h * D ^ h * P ^ h)) =
            8 * w * ((2 ^ h * 2 ^ h) * C ^ h * D ^ h * (P ^ h * P ^ h)) := by ring
        _ = 16 * w * C ^ h * D ^ h * P := by
          rw [hpowTwo, hpowP]
          ring
end Auto
