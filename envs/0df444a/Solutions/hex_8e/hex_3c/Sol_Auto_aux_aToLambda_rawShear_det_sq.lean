-- Prove2me | solution 1 for Auto.aux_aToLambda.rawShear_det_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:15:11.841891+00:00
-- url     : https://prove2.me/submissions/01d9ce67-bf1c-4c90-8a18-c03bec761fe8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_62.hex_20.Thm_Auto_aux_aToLambda_rawShearLinearEquiv_comp_self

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
    LinearMap.det (rawShearLinearEquiv i).toLinearMap ^ 2 = 1 := by
  rw [pow_two, ← LinearMap.det_comp, rawShearLinearEquiv_comp_self, LinearMap.det_id]
end Auto.aux_aToLambda
