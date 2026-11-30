-- Prove2me | solution 1 for Auto.aux_mainAuxOne_twistedAverage_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:09.208473+00:00
-- url     : https://prove2.me/submissions/43894bed-61f3-435b-931f-c271bd633707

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
theorem _root_.solution {n : ℕ} (psi : SchwartzMap ℝ ℝ)
    (s : ℝ) (hs : 0 < s)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    twistedAverage (aux_mainAuxOne_windowSchwartz psi s hs) f =
      twistedAverageAtScale s (fun x ↦ psi x) f := by
  unfold twistedAverage twistedAverageAtScale
  congr 1
end Auto
