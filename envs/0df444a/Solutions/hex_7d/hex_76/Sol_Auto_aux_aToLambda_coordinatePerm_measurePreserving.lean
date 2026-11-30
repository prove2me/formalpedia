-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinatePerm_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:29:26.141161+00:00
-- url     : https://prove2.me/submissions/756e1cff-8303-4a1f-86ab-2b351c2137dc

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
    MeasurePreserving (coordinatePerm d i) volume volume := by
  change MeasurePreserving
    (fun x : RealVector (d + 1) =>
      Equiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ) (indexPerm d i) x)
    volume volume
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin (d + 1) => ℝ)
    (indexPerm d i)
end Auto.aux_aToLambda
