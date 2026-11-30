-- Prove2me | solution 1 for greenOp_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:08.784422+00:00
-- url     : https://prove2.me/submissions/83511e97-a7aa-47e3-863c-b4ab51dde138

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3c.hex_c0.Thm_green_duality_L2
public import Theorems.hex_d0.hex_be.Thm_inner_greenOp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f g : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ⟪greenOp ha hA f, g⟫_ℝ = ⟪f, greenOp ha hA g⟫_ℝ := by
  rw [inner_greenOp, real_inner_comm, inner_greenOp]
  have := green_duality_L2 (memLp_mul_weight ha hA (Lp.memLp f))
    (ha.stronglyMeasurable.mul (Lp.stronglyMeasurable f))
    (memLp_mul_weight ha hA (Lp.memLp g)) (ha.stronglyMeasurable.mul (Lp.stronglyMeasurable g))
  exact this
