-- Prove2me | solution 1 for inner_weightLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:03.428655+00:00
-- url     : https://prove2.me/submissions/63d9a5c1-d056-4135-8aac-c448aee77731

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1))
    (e : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ⟪e, weightLp hw hψ⟫_ℝ = ∫ x in ball (0 : ℂ) 1, e x * (a x * ψ x) := by
  rw [inner_Lp_eq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_weight_test hw hψ).coeFn_toLp] with x hx
  rw [weightLp, hx]
