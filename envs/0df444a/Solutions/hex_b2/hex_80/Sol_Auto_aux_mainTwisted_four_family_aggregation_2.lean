-- Prove2me | solution 2 for Auto.aux_mainTwisted_four_family_aggregation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:07.34114+00:00
-- url     : https://prove2.me/submissions/42c24740-7bde-48a1-b665-28af460cdf12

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
open Filter Finset Topology
namespace Auto
theorem _root_.solution
    {R E0 E1 E2 E3 : ℝ≥0∞} {C0 C1 C2 C3 : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : E0 ≤ ENNReal.ofReal C0 * R)
    (h1 : E1 ≤ (64 : ℝ≥0∞) * (ENNReal.ofReal C1 * R))
    (h2 : E2 ≤ ENNReal.ofReal C2 * R)
    (h3 : E3 ≤ (64 : ℝ≥0∞) * (ENNReal.ofReal C3 * R)) :
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
      ENNReal.ofReal (4 * (C0 + 64 * C1 + C2 + 64 * C3)) * R := by
  have h64C1 : 0 ≤ 64 * C1 := mul_nonneg (by norm_num) hC1
  have h64C3 : 0 ≤ 64 * C3 := mul_nonneg (by norm_num) hC3
  have h01 : 0 ≤ C0 + 64 * C1 := add_nonneg hC0 h64C1
  have h012 : 0 ≤ C0 + 64 * C1 + C2 := add_nonneg h01 hC2
  have hsum :
      E0 + E1 + E2 + E3 ≤
        (ENNReal.ofReal C0 + 64 * ENNReal.ofReal C1 + ENNReal.ofReal C2 +
          64 * ENNReal.ofReal C3) * R := by
    calc
      E0 + E1 + E2 + E3 ≤
          (ENNReal.ofReal C0 * R) +
            (64 * (ENNReal.ofReal C1 * R)) +
            (ENNReal.ofReal C2 * R) +
            (64 * (ENNReal.ofReal C3 * R)) := by
              gcongr
      _ = (ENNReal.ofReal C0 + 64 * ENNReal.ofReal C1 + ENNReal.ofReal C2 +
          64 * ENNReal.ofReal C3) * R := by ring
  calc
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
        (4 : ℝ≥0∞) *
          ((ENNReal.ofReal C0 + 64 * ENNReal.ofReal C1 + ENNReal.ofReal C2 +
            64 * ENNReal.ofReal C3) * R) := by
              gcongr
    _ = ENNReal.ofReal (4 * (C0 + 64 * C1 + C2 + 64 * C3)) * R := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [ENNReal.ofReal_add h012 h64C3]
      rw [ENNReal.ofReal_add h01 hC2]
      rw [ENNReal.ofReal_add hC0 h64C1]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
      ring
end Auto
