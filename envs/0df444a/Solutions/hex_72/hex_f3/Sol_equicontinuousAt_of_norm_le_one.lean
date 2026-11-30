-- Prove2me | solution 1 for equicontinuousAt_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:33.628242+00:00
-- url     : https://prove2.me/submissions/295cccc3-7f4e-40b4-91b2-9e372d799ef8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ 1) {z : ℂ}
    (hz : z ∈ U) : EquicontinuousAt F z := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hsub : ∀ y ∈ ball z r, closedBall y r ⊆ U := by
    intro y hy w hw
    apply hεU
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hw
    calc dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
      _ < r + r := by linarith
      _ < ε := by rw [hr]; linarith
  have hderiv : ∀ i, ∀ y ∈ ball z r, ‖deriv (F i) y‖ ≤ 1 / r := by
    intro i y hy
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball y hr0.ne']
      exact (hF i).mono (hsub y hy)
    · intro w hw
      exact hb i w (hsub y hy (sphere_subset_closedBall hw))
  have hdiff : ∀ i, ∀ y ∈ ball z r, DifferentiableAt ℂ (F i) y := by
    intro i y hy
    exact (hF i).differentiableAt (hU.mem_nhds (hsub y hy (mem_closedBall_self hr0.le)))
  have hlip : ∀ i, ∀ y ∈ ball z r, ‖F i y - F i z‖ ≤ 1 / r * ‖y - z‖ := fun i y hy =>
    (convex_ball z r).norm_image_sub_le_of_norm_deriv_le (hdiff i) (hderiv i)
      (mem_ball_self hr0) hy
  rw [Metric.equicontinuousAt_iff]
  intro e he
  refine ⟨min r (e * r / 2), by positivity, fun y hy i => ?_⟩
  have hy1 : y ∈ ball z r := mem_ball.2 (lt_of_lt_of_le hy (min_le_left _ _))
  have hy2 : dist y z < e * r / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [dist_comm, dist_eq_norm]
  calc ‖F i y - F i z‖ ≤ 1 / r * ‖y - z‖ := hlip i y hy1
    _ ≤ 1 / r * (e * r / 2) := by
        gcongr; rw [← dist_eq_norm]; exact hy2.le
    _ = e / 2 := by field_simp
    _ < e := by linarith
