-- Prove2me | solution 1 for test_eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:17:27.66632+00:00
-- url     : https://prove2.me/submissions/5f13edda-73d3-4ace-ab87-1d3267ed5f71

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}
theorem _root_.solution (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) {x : ℂ}
    (hx : x ∉ ball (0 : ℂ) 1) : q x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hq.2.2 h)
