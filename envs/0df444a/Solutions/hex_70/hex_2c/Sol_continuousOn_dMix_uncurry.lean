-- Prove2me | solution 1 for continuousOn_dMix_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:05.964132+00:00
-- url     : https://prove2.me/submissions/efdd473d-7fdd-472f-95f7-29f7c124b6f1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_41.hex_1b.Thm_continuousOn_derivG_circ


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (Function.uncurry (dMix G)) (Icc 0 b ×ˢ univ) := by
  have h2 : ContinuousOn (deriv (deriv G)) (ball 0 1) :=
    ((hG.deriv isOpen_ball).deriv isOpen_ball).continuousOn
  have hγ : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I) := by fun_prop
  have hmem : ∀ p ∈ Icc 0 b ×ˢ (univ : Set ℝ), (p.1 : ℂ) * exp (p.2 * I) ∈ ball (0 : ℂ) 1 :=
    fun p hp => circ_mem_ball ⟨hp.1.1, lt_of_le_of_lt hp.1.2 hb⟩ p.2
  have hc2 := h2.comp hγ.continuousOn hmem
  have hc1 := continuousOn_derivG_circ hG hb
  have : Function.uncurry (dMix G) = fun p : ℝ × ℝ =>
      I * exp (p.2 * I) * deriv G (p.1 * exp (p.2 * I)) +
        I * p.1 * exp (p.2 * I) * exp (p.2 * I) * deriv (deriv G) (p.1 * exp (p.2 * I)) := by
    funext p; rfl
  rw [this]
  refine ContinuousOn.add ?_ ?_
  · exact (Continuous.continuousOn (by fun_prop)).mul hc1
  · exact (Continuous.continuousOn (by fun_prop)).mul hc2
