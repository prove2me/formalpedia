-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinate_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:33:16.442307+00:00
-- url     : https://prove2.me/submissions/f4b8c301-e515-4aed-a1f9-868d9cc05dd4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_21.hex_98.Thm_Auto_aux_aToLambda_rawShear_measurePreserving
public import Theorems.hex_7d.hex_76.Thm_Auto_aux_aToLambda_coordinatePerm_measurePreserving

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
    MeasurePreserving (coordinate d i) volume volume := by
  exact (rawShear_measurePreserving i).comp (coordinatePerm_measurePreserving d i)
end Auto.aux_aToLambda
