-- Prove2me | solution 1 for continuous_jac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:49:59.316998+00:00
-- url     : https://prove2.me/submissions/7a87009b-eb8f-46d4-a5f4-75709b75dc57

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous (jac G r) := by
  have hdF : ContinuousOn (deriv G) (ball 0 1) := (hG.deriv isOpen_ball).continuousOn
  have hγ : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  unfold jac
  exact continuous_const.mul ((hdF.comp_continuous hγ (circ_mem_ball hr)).norm.pow 2)
