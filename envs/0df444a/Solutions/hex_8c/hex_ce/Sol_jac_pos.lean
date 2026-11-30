-- Prove2me | solution 1 for jac_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:14.426121+00:00
-- url     : https://prove2.me/submissions/bc9e461b-1224-45a9-8a55-b15dbf9cb05f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : 0 < jac G r θ := by
  have h := deriv_ne_zero_of_injOn isOpen_ball hG hinj
    (circ_mem_ball (Ioo_subset_Ico_self hr) θ)
  unfold jac
  have := norm_pos_iff.2 h
  have := hr.1
  positivity
