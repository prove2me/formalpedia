-- Prove2me | solution 1 for norm_weightLp_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:38.484139+00:00
-- url     : https://prove2.me/submissions/50bf10eb-9630-4c7b-b417-1af073565363

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_04.hex_ae.Thm_norm_toLp_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {ψ : ℂ → ℝ}
    (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    ‖weightLp hw hψ‖ ^ 2 = ∫ x in ball (0 : ℂ) 1, (a x ^ 2 * ψ x) * ψ x := by
  rw [weightLp, norm_toLp_sq]
  congr 1; funext x; ring
