-- Prove2me | solution 1 for Auto.aux_atomicOne_extendMiddle_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:49:22.966786+00:00
-- url     : https://prove2.me/submissions/c0a41ce6-c3a3-4506-9535-11fa4b87a2e1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : Fin (OrderedFinpartition.atomic 1).length) :
    (∏ j, C_gaussianBumpDecay
      (((OrderedFinpartition.atomic 1).extendMiddle x).partSize j) 4) =
      C_gaussianBumpDecay 2 4 := by
  have hpartSize : ((OrderedFinpartition.atomic 1).extendMiddle x).partSize x = 2 := by
    rw [OrderedFinpartition.extendMiddle_partSize]
    rw [Function.update_self]
    change 1 + 1 = 2
    norm_num
  let : Unique (Fin ((OrderedFinpartition.atomic 1).extendMiddle x).length) := by
    change Unique (Fin 1)
    infer_instance
  rw [Fintype.prod_unique]
  have hdefault : (default : Fin ((OrderedFinpartition.atomic 1).extendMiddle x).length) = x :=
    Subsingleton.elim _ _
  rw [hdefault, hpartSize]
end Auto
