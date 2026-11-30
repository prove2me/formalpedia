-- Prove2me | solution 1 for Auto.diagonalBandReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:58:45.614642+00:00
-- url     : https://prove2.me/submissions/af7dcfac-ac60-4903-ab39-60357b575c4c

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_f2.hex_6a.Thm_Auto_seminorm_diagonalBand_interior
public import Theorems.hex_32.hex_ed.Thm_Auto_seminorm_diagonalBand_endpoint
public import Theorems.hex_8f.hex_f9.Thm_Auto_eighth_height_tsum
public import Theorems.hex_d0.hex_af.Thm_Auto_quarter_height_tsum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData) :
    ∑' h : ℕ,
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (aux_diagonalBandSequence D h) ≤ ENNReal.ofReal C_diagonalBandReduction := by
  rcases (show n = 2 ∨ 2 < n by omega) with rfl | hn
  · calc
      ∑' h : ℕ,
          kernelSequenceSeminorm 2 1 (by omega) (by omega)
            (aux_diagonalBandSequence D h) ≤
          ∑' h : ℕ, ENNReal.ofReal
            (C_increaseDataReduction * Real.rpow 2 (-((h : ℝ) / 4))) :=
        ENNReal.tsum_le_tsum fun h => by
          simpa [neg_div] using seminorm_diagonalBand_endpoint D h
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 3 * C_increaseDataReduction) :=
        quarter_height_tsum C_increaseDataReduction CincreaseDataReduction_nonneg
      _ ≤ ENNReal.ofReal C_diagonalBandReduction := by
        apply ENNReal.ofReal_le_ofReal
        unfold C_diagonalBandReduction
        have hleft : 0 ≤ (2 : ℝ) ^ 4 *
            Real.sqrt (C_nReduction * C_increaseDataReduction) := by positivity
        linarith
  · calc
      ∑' h : ℕ,
          kernelSequenceSeminorm n 1 (by omega) (by omega)
            (aux_diagonalBandSequence D h) ≤
          ∑' h : ℕ, ENNReal.ofReal
            (Real.sqrt (C_nReduction * C_increaseDataReduction) *
              Real.rpow 2 (-((h : ℝ) / 8))) :=
        ENNReal.tsum_le_tsum fun h => by
          simpa [neg_div] using seminorm_diagonalBand_interior hn D h
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 4 *
          Real.sqrt (C_nReduction * C_increaseDataReduction)) :=
        eighth_height_tsum _ (Real.sqrt_nonneg _)
      _ ≤ ENNReal.ofReal C_diagonalBandReduction := by
        apply ENNReal.ofReal_le_ofReal
        unfold C_diagonalBandReduction
        have hright : 0 ≤ (2 : ℝ) ^ 3 * C_increaseDataReduction :=
          mul_nonneg (by positivity) CincreaseDataReduction_nonneg
        linarith
end Auto
