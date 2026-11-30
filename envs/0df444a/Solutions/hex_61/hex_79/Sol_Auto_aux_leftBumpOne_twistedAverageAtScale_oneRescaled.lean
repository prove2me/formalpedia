-- Prove2me | solution 1 for Auto.aux_leftBumpOne_twistedAverageAtScale_oneRescaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:49:44.027134+00:00
-- url     : https://prove2.me/submissions/0b033f27-fba9-4341-b480-0e2cee150c61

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
theorem _root_.solution {n : ℕ}
    (phi : ℝ → ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (t lambda : ℝ) (ht : 0 < t) (hlambda : 0 < lambda) :
    twistedAverageAtScale t (aux_oneRescaled lambda phi) f =
      twistedAverageAtScale (t * lambda) phi f := by
  unfold twistedAverageAtScale
  unfold aux_twistedAverageAtScale aux_twistedAverage aux_oneRescaled
  funext x
  congr 1
  funext s
  congr 1
  field_simp [ht.ne', hlambda.ne']
end Auto
