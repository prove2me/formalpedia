-- Prove2me | solution 1 for Auto.aux_faaAtomicOne_sum_branches
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:55:08.910828+00:00
-- url     : https://prove2.me/submissions/ddad9d05-331b-4904-9f4b-6e2dd8387202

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
theorem _root_.solution (F : OrderedFinpartition 3 → ℝ) :
    (∑ x : Fin (OrderedFinpartition.atomic 1).length,
      (F ((OrderedFinpartition.atomic 1).extendMiddle x).extendLeft +
        ∑ x_1 : Fin ((OrderedFinpartition.atomic 1).extendMiddle x).length,
          F (((OrderedFinpartition.atomic 1).extendMiddle x).extendMiddle x_1))) =
      F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft) +
        F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
          aux_faaAtomicOneMiddleIndex) := by
  let : Unique (Fin (OrderedFinpartition.atomic 1).length) := by
    change Unique (Fin 1)
    infer_instance
  rw [Fintype.sum_unique]
  have hdefault : (default : Fin (OrderedFinpartition.atomic 1).length) =
      aux_faaAtomicOneIndex := Subsingleton.elim _ _
  rw [hdefault]
  let : Unique
      (Fin ((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).length) := by
    change Unique (Fin 1)
    infer_instance
  rw [Fintype.sum_unique]
  have hdefault' :
      (default : Fin ((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).length) =
        aux_faaAtomicOneMiddleIndex := Subsingleton.elim _ _
  rw [hdefault']
end Auto
