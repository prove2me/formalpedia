-- Prove2me | solution 1 for cutB_mul_smooth_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:28.226065+00:00
-- url     : https://prove2.me/submissions/923a9eeb-b8b4-474f-90d8-d457d12d78e4

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_25.hex_26.Thm_contDiff_cutB
public import Theorems.hex_0b.hex_5f.Thm_cutB_eq_zero


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {w : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 R)) {t : ℝ} (ht : 0 < t) :
    (fun x => cutB t x * w x) ∈ testFunctions (ball (0 : ℂ) 1) := by
  have hsupp : Function.support (fun x => cutB t x * w x) ⊆ {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} := by
    intro z hz
    by_contra h
    simp only [mem_setOf_eq, not_le] at h
    exact hz (by simp [cutB_eq_zero ht (by linarith)])
  have hcl : IsClosed {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} :=
    isClosed_le (continuous_norm.pow 2) continuous_const
  have hsub : {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} ⊆ ball 0 1 := by
    intro z hz
    simp only [mem_setOf_eq] at hz
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg z]
  have hts : tsupport (fun x => cutB t x * w x) ⊆ {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} :=
    closure_minimal hsupp hcl
  refine ⟨?_, HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl
    (hsub.trans ball_subset_closedBall)) fun z hz => by
      by_contra h; exact hz (hsupp h), hts.trans hsub⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ ball (0 : ℂ) R
  · exact (contDiff_cutB t).contDiffAt.mul (hw.contDiffAt (isOpen_ball.mem_nhds hz))
  · have hz1 : z ∉ closedBall (0 : ℂ) 1 := fun h =>
      hz (closedBall_subset_ball hR h)
    have hev : (fun x => cutB t x * w x) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz1] with y hy
      have : y ∉ {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} := fun h =>
        hy (ball_subset_closedBall (hsub h))
      by_contra h; exact this (hsupp h)
    exact contDiffAt_const.congr_of_eventuallyEq hev
