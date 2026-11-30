-- Prove2me | solution 2 for Auto.aux_mainTwisted_ennreal_four_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:04.391396+00:00
-- url     : https://prove2.me/submissions/7727f40b-5e87-478f-9a27-f447df07cf16

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_30.hex_57.Thm_Auto_aux_mainTwisted_ennreal_add_sq_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution (a b c d : ℝ≥0∞) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  calc
    (a + b + c + d) ^ 2 = ((a + b) + (c + d)) ^ 2 := by ring
    _ ≤ 2 * ((a + b) ^ 2 + (c + d) ^ 2) :=
      aux_mainTwisted_ennreal_add_sq_le _ _
    _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * (c ^ 2 + d ^ 2)) := by
      gcongr
      · exact aux_mainTwisted_ennreal_add_sq_le _ _
      · exact aux_mainTwisted_ennreal_add_sq_le _ _
    _ = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
end Auto
