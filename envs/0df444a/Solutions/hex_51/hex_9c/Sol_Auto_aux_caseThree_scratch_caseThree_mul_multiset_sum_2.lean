-- Prove2me | solution 2 for Auto.aux_caseThree.scratch_caseThree_mul_multiset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:37.735543+00:00
-- url     : https://prove2.me/submissions/ee638bd1-58ee-42c6-81f4-a12fe83ef3d0

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {α : Type*} (a : ℝ) (P : Multiset α)
    (g : α → ℝ) :
    a * (P.map g).sum = (P.map fun q => a * g q).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons q P ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [mul_add, ih]
end Auto.aux_caseThree
