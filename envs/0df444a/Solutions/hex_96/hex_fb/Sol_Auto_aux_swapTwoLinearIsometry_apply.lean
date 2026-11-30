-- Prove2me | solution 1 for Auto.aux_swapTwoLinearIsometry_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:05:15.529725+00:00
-- url     : https://prove2.me/submissions/19b9a96f-205d-4c63-a640-065c73e79c2b

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (u : EuclideanSpace ℝ (Fin 2)) :
    aux_swapTwoLinearIsometry u = aux_swapTwo u := by
  ext i
  fin_cases i <;> simp [aux_swapTwoLinearIsometry, aux_swapTwo, Equiv.piCongrLeft']
end Auto
