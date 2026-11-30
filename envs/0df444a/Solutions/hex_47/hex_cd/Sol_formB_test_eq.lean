-- Prove2me | solution 1 for formB_test_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:45.243158+00:00
-- url     : https://prove2.me/submissions/76fa3012-1408-4972-a2f9-87e003dec5b9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b5.hex_df.Thm_greenPot_test

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {p q : ℂ → ℝ} (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    formB p q = ∫ x in ball (0 : ℂ) 1, p x * greenPot q x := by
  unfold formB
  simp_rw [(greenPot_test hq).2.2]
