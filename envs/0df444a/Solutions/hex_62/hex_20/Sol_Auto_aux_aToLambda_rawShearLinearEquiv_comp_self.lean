-- Prove2me | solution 1 for Auto.aux_aToLambda.rawShearLinearEquiv_comp_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:09:30.722981+00:00
-- url     : https://prove2.me/submissions/27243e57-bdeb-4985-803b-8a405ee23b7c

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
theorem _root_.solution (i : Fin n) :
    (rawShearLinearEquiv i).toLinearMap.comp (rawShearLinearEquiv i).toLinearMap =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact rawShear_involutive i x
end Auto.aux_aToLambda
