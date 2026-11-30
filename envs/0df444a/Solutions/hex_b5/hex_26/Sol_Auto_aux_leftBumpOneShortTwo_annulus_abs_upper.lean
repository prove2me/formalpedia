-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_annulus_abs_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:49.999284+00:00
-- url     : https://prove2.me/submissions/af7c64c3-a4da-4b9f-ab03-086ba633a350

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
theorem _root_.solution {xi : ℝ}
    (hxi : xi ∈ aux_frequencyAnnulus) : |xi| ≤ 1 := by
  rcases hxi with hxi | hxi
  · rw [abs_of_nonpos (by linarith [hxi.2])]
    linarith [hxi.1]
  · rw [abs_of_nonneg (by linarith [hxi.1])]
    exact hxi.2
end Auto
