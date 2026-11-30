-- Prove2me | solution 1 for integrable_radial_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:39.616846+00:00
-- url     : https://prove2.me/submissions/c037e312-92e1-4a43-9416-516b977e586a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {χ0 : ℝ → ℝ} (hχ : Continuous χ0) {ρ1 : ℝ}
    (hχ0 : ∀ r, ρ1 ≤ r → χ0 r = 0) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 ρ1)) :
    Integrable fun y : ℂ => (χ0 ‖y‖ : ℂ) * g y := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall 0 ρ1) ?_ ?_
  · exact ContinuousOn.integrableOn_compact (isCompact_closedBall 0 ρ1)
      ((by fun_prop : Continuous fun y : ℂ => (χ0 ‖y‖ : ℂ)).continuousOn.mul hg)
  · intro y hy
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    simp [hχ0 _ hy.le]
