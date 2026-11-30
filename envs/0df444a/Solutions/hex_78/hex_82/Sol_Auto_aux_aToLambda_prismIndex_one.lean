-- Prove2me | solution 1 for Auto.aux_aToLambda.prismIndex_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:16:09.277133+00:00
-- url     : https://prove2.me/submissions/4891e14b-5501-4a24-881a-d8212f72d638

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
theorem _root_.solution (d : ℕ) (i : Fin (d + 1)) :
    prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i = i := by
  apply Fin.ext
  simp [prismIndex]
end Auto.aux_aToLambda
