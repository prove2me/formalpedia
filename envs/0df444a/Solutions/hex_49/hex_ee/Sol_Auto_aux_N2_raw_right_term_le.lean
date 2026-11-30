-- Prove2me | solution 1 for Auto.aux_N2_raw_right_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:14:18.413412+00:00
-- url     : https://prove2.me/submissions/a567f006-1ef8-475c-80ab-837ae0fae076

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_50.hex_ad.Thm_Auto_aux_N2_right_term_le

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
    let summand : OrderedFinpartition 2 → ℝ := fun c =>
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 4)
    summand ((OrderedFinpartition.extendEquiv 1)
      ⟨OrderedFinpartition.atomic 1, some x⟩) ≤ 9 * 45600 := by
  let summand : OrderedFinpartition 2 → ℝ := fun c =>
    C_derivativeEstimateForG c.length *
      (∏ j, C_gaussianBumpDecay (c.partSize j) 4)
  change summand ((OrderedFinpartition.extendEquiv 1)
    ⟨OrderedFinpartition.atomic 1, some x⟩) ≤ 9 * 45600
  have summand_congr {c d : OrderedFinpartition 2} (h : c = d) :
      summand c = summand d := by
    subst d
    rfl
  have heq :
      (OrderedFinpartition.extendEquiv 1)
          ⟨OrderedFinpartition.atomic 1, some x⟩ =
        (OrderedFinpartition.atomic 1).extendMiddle x := by
    rw [OrderedFinpartition.extendEquiv_apply, OrderedFinpartition.extend_some]
  calc
    summand ((OrderedFinpartition.extendEquiv 1)
        ⟨OrderedFinpartition.atomic 1, some x⟩) =
      summand ((OrderedFinpartition.atomic 1).extendMiddle x) := summand_congr heq
    _ ≤ 9 * 45600 := by
      dsimp [summand]
      exact aux_N2_right_term_le x
end Auto
