-- Prove2me | solution 1 for Auto.aux_band_subset_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:54:43.291911+00:00
-- url     : https://prove2.me/submissions/70be4900-5aa3-4229-8b72-54eb714d7bd6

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
theorem _root_.solution (r : ℝ) (hr : 0 ≤ r) :
    Set.Icc (-r) (-(r / 8)) ∪ Set.Icc (r / 8) r ⊆
      {x : ℝ | r / 8 ≤ |x| ∧ |x| ≤ 8 * r} := by
  intro x hx
  rcases hx with hx | hx
  · have hxnonpos : x ≤ 0 := by linarith [hx.2]
    change r / 8 ≤ |x| ∧ |x| ≤ 8 * r
    rw [abs_of_nonpos hxnonpos]
    constructor <;> linarith [hx.1, hx.2]
  · have hxnonneg : 0 ≤ x := by linarith [hx.1]
    change r / 8 ≤ |x| ∧ |x| ≤ 8 * r
    rw [abs_of_nonneg hxnonneg]
    constructor
    · exact hx.1
    · nlinarith [hx.2, hr]
end Auto
