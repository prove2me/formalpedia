-- Prove2me | solution 1 for Auto.aux_mainTwisted_four_family_aggregation_main_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:41.692815+00:00
-- url     : https://prove2.me/submissions/4cbac926-5dc3-4800-aa52-ee5fe7dee896

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_e2.hex_e3.Thm_Auto_aux_mainTwisted_four_family_aggregation_ofReal_weights

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n : ℕ}
    {R E0 E1 E2 E3 : ℝ≥0∞}
    (hC0 : 0 ≤ C_mainBumpOne n) (hC1 : 0 ≤ C_mainBumpTwo n)
    (hC2 : 0 ≤ C_leftBump n) (hC3 : 0 ≤ C_leftBumpOne n)
    (h0 : E0 ≤ ENNReal.ofReal (C_mainBumpOne n) * R)
    (h1 : E1 ≤ ENNReal.ofReal (64 * C_mainBumpTwo n) * R)
    (h2 : E2 ≤ ENNReal.ofReal (C_leftBump n) * R)
    (h3 : E3 ≤ ENNReal.ofReal (64 * C_leftBumpOne n) * R) :
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
      ENNReal.ofReal (C_mainTwistedTheorem n) * R := by
  have hC : C_mainTwistedTheorem n =
      4 * (C_mainBumpOne n + 64 * C_mainBumpTwo n + C_leftBump n +
        64 * C_leftBumpOne n) := by
    norm_num [C_mainTwistedTheorem]
  rw [hC]
  exact aux_mainTwisted_four_family_aggregation_ofReal_weights hC0 hC1 hC2 hC3 h0 h1 h2 h3
end Auto
