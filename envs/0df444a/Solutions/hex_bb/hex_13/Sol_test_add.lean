-- Prove2me | solution 1 for test_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:01.113595+00:00
-- url     : https://prove2.me/submissions/8502ffa6-3d96-4a53-bb6b-85b5b79892f6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {p r : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hr : r ∈ testFunctions (ball (0 : ℂ) 1)) (s : ℝ) :
    (fun x => p x + s * r x) ∈ testFunctions (ball (0 : ℂ) 1) :=
  (testFunctions _).add_mem hp ((testFunctions _).smul_mem s hr)
