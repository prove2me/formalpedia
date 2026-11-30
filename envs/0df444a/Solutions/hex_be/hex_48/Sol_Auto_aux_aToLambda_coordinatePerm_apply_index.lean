-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinatePerm_apply_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:29:16.009475+00:00
-- url     : https://prove2.me/submissions/dde707af-569a-4ad5-b393-5a3853ca325e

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
theorem _root_.solution (d : ℕ) (i : Fin (d + 1))
    (x : RealVector (d + 1)) (j : Fin (d + 1)) :
    coordinatePerm d i x (indexPerm d i j) = x j := by
  change (Equiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ)
    (indexPerm d i) x) (indexPerm d i j) = x j
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (d + 1) => ℝ)
    (indexPerm d i) x j
end Auto.aux_aToLambda
