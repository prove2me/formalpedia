-- Prove2me | solution 1 for Auto.aux_aToLambda.indexPerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:13:38.693147+00:00
-- url     : https://prove2.me/submissions/c8c88cac-889e-40d1-a32c-e00b11cc79e9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) (i : Fin (d + 1)) (j : Fin d) :
    indexPerm d i j.succ = i.succAbove j := by
  simp [indexPerm]
end Auto.aux_aToLambda
