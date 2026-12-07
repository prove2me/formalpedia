-- Prove2me | solution 2 for Auto.aux_aToLambda.indexPerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:21.028269+00:00
-- url     : https://prove2.me/submissions/26d81c92-c76e-4f00-ab87-b03eb5795817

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
theorem solution (d : ℕ) (i : Fin (d + 1)) (j : Fin d) :
    indexPerm d i j.succ = i.succAbove j := by 
  rfl
