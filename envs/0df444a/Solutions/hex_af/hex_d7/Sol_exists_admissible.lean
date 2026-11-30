-- Prove2me | solution 1 for exists_admissible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:58.442034+00:00
-- url     : https://prove2.me/submissions/b7d00f56-0397-4452-a315-2e71aa99b39f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d3.hex_0c.Thm_exists_sqrt_of_simplyConnected
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω]
    (hne : Ω ≠ univ) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) : ∃ f, Admissible Ω z₀ f := by
  have hUc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Ω := by
    by_contra h; push_neg at h; exact hne (eq_univ_of_forall h)
  have hza : ∀ z ∈ Ω, z - a ≠ 0 := fun z hz h => ha (sub_eq_zero.1 h ▸ hz)
  obtain ⟨g, hgd, hgsq⟩ := exists_sqrt_of_simplyConnected hΩ
    (f := fun z => z - a) (differentiableOn_id.sub_const a) hza
  have hginj : InjOn g Ω := by
    intro z hz w hw h
    have := hgsq z hz
    rw [h, hgsq w hw] at this
    linear_combination -this
  have hgneg : ∀ z ∈ Ω, ∀ w ∈ Ω, g z ≠ -g w := by
    intro z hz w hw h
    have h1 := hgsq z hz
    rw [h, neg_sq, hgsq w hw] at h1
    have hzw : w = z := by linear_combination h1
    subst hzw
    have : g w = 0 := by linear_combination h / 2
    exact hza w hw (by rw [← hgsq w hw, this]; ring)
  have hopen : IsOpen (g '' Ω) := isOpen_image_of_injOn hΩ hUc hgd hginj subset_rfl hΩ
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hopen (g z₀) ⟨z₀, hz₀, rfl⟩
  have hfar : ∀ z ∈ Ω, ρ ≤ ‖g z + g z₀‖ := by
    intro z hz
    by_contra hlt
    push_neg at hlt
    have : -g z ∈ ball (g z₀) ρ := by
      rw [mem_ball, dist_eq_norm, ← norm_neg]
      have hneg : -(-g z - g z₀) = g z + g z₀ := by abel
      rwa [hneg]
    obtain ⟨w, hw, hgw⟩ := hρsub this
    exact hgneg w hw z hz hgw
  have hne0 : ∀ z ∈ Ω, g z + g z₀ ≠ 0 := fun z hz h => by
    have := hfar z hz; rw [h, norm_zero] at this; linarith
  have hinvle : ∀ z ∈ Ω, ‖(g z + g z₀)⁻¹‖ ≤ 1 / ρ := by
    intro z hz
    rw [norm_inv, one_div]
    exact inv_anti₀ hρ (hfar z hz)
  refine ⟨fun z => ((ρ / 4 : ℝ) : ℂ) * ((g z + g z₀)⁻¹ - (g z₀ + g z₀)⁻¹), ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableWithinAt.const_mul
    apply DifferentiableWithinAt.sub_const
    exact ((hgd z hz).add_const _).inv (hne0 z hz)
  · intro z hz w hw h
    simp only at h
    have hρ4 : ((ρ / 4 : ℝ) : ℂ) ≠ 0 := by
      have : ρ / 4 ≠ 0 := by positivity
      exact_mod_cast this
    have h1 := mul_left_cancel₀ hρ4 h
    have h2 : (g z + g z₀)⁻¹ = (g w + g z₀)⁻¹ := by linear_combination h1
    rw [inv_inj] at h2
    exact hginj hz hw (by linear_combination h2)
  · intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ρ / 4 * ‖(g z + g z₀)⁻¹ - (g z₀ + g z₀)⁻¹‖
        ≤ ρ / 4 * (‖(g z + g z₀)⁻¹‖ + ‖(g z₀ + g z₀)⁻¹‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ρ / 4 * (1 / ρ + 1 / ρ) := by
          gcongr
          · exact hinvle z hz
          · exact hinvle z₀ hz₀
      _ = 1 / 2 := by field_simp; ring
      _ < 1 := by norm_num
  · simp
