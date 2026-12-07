-- Prove2me | solution 2 for dirichletEigenvalue_eq_minmax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:51.304313+00:00
-- url     : https://prove2.me/submissions/ae5013d3-40e1-4566-adc9-e3cea002a37d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem solution (Ω : Set ℂ) (j : ℕ) :
    dirichletEigenvalue Ω j = minmax (testFunctions Ω) rayleigh j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
