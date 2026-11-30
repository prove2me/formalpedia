-- Prove2me | solution 1 for formB_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:10.97813+00:00
-- url     : https://prove2.me/submissions/a37b3840-c334-475d-8cc1-a95e52ece4ea

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_23.hex_6a.Thm_gradInner_self
public import Theorems.hex_40.hex_79.Thm_DiskNice_green_first
public import Theorems.hex_b5.hex_df.Thm_greenPot_test
public import Theorems.hex_47.hex_cd.Thm_formB_test_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {q : ℂ → ℝ} (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    0 ≤ formB q q := by
  obtain ⟨hn, hL, -⟩ := greenPot_test hq
  rw [formB_test_eq hq]
  have h1 : ∫ x in ball (0 : ℂ) 1, q x * greenPot q x =
      -∫ x in ball (0 : ℂ) 1, greenPot q x * Laplacian.laplacian (greenPot q) x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [hL x hx]; ring
  rw [h1, ← hn.green_first hn]
  exact setIntegral_nonneg measurableSet_ball fun x _ => by
    rw [gradInner_self]; positivity
