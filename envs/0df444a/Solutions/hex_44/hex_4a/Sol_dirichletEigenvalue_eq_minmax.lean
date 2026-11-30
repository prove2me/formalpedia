-- Prove2me | solution 1 for dirichletEigenvalue_eq_minmax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:19.070505+00:00
-- url     : https://prove2.me/submissions/7f2b1f49-cf7c-4348-84fe-e1dd143221e9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (Ω : Set ℂ) (j : ℕ) :
    dirichletEigenvalue Ω j = minmax (testFunctions Ω) rayleigh j := rfl
