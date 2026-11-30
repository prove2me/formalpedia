-- Prove2me | solution 1 for exists_extremal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:03.19636+00:00
-- url     : https://prove2.me/submissions/b9bee6eb-d603-467b-91b0-2f1e968a133f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_61.hex_d3.Thm_montel
public import Theorems.hex_fa.hex_f6.Thm_hurwitz_injOn
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
public import Theorems.hex_af.hex_d7.Thm_exists_admissible
public import Theorems.hex_dc.hex_a5.Thm_norm_deriv_le_of_admissible

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω]
    (hne : Ω ≠ univ) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ f, Admissible Ω z₀ f ∧ ∀ g, Admissible Ω z₀ g → ‖deriv g z₀‖ ≤ ‖deriv f z₀‖ := by
  have hUc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨r, hr, hrsub⟩ : ∃ r > 0, closedBall z₀ r ⊆ Ω := by
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hεsub⟩
  set S : Set ℝ := {t | ∃ g, Admissible Ω z₀ g ∧ ‖deriv g z₀‖ = t} with hS
  obtain ⟨f₁, hf₁⟩ := exists_admissible hΩ hne hz₀
  have hSne : S.Nonempty := ⟨_, f₁, hf₁, rfl⟩
  have hSbdd : BddAbove S := ⟨1 / r, by
    rintro t ⟨g, hg, rfl⟩
    exact norm_deriv_le_of_admissible hr hrsub hg⟩
  have hMpos : 0 < sSup S := by
    have h1 : ‖deriv f₁ z₀‖ ≤ sSup S := le_csSup hSbdd ⟨f₁, hf₁, rfl⟩
    have h2 : 0 < ‖deriv f₁ z₀‖ :=
      norm_pos_iff.2 (deriv_ne_zero_of_injOn hΩ hf₁.1 hf₁.2.1 hz₀)
    linarith
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  choose F hF hFu using huS
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨f, hconv⟩ := montel l hΩ (fun n => (hF n).1)
    (fun n z hz => (mem_ball_zero_iff.1 ((hF n).2.2.1 hz)).le)
  have hfd : DifferentiableOn ℂ f Ω :=
    hconv.differentiableOn (Eventually.of_forall fun n => (hF n).1) hΩ
  have hderiv : Tendsto (fun n => deriv (F n) z₀) (l : Filter ℕ) (𝓝 (deriv f z₀)) :=
    (hconv.deriv (Eventually.of_forall fun n => (hF n).1) hΩ).tendsto_at hz₀
  have hnorm : ‖deriv f z₀‖ = sSup S := by
    have h1 : Tendsto (fun n => ‖deriv (F n) z₀‖) (l : Filter ℕ) (𝓝 ‖deriv f z₀‖) :=
      hderiv.norm
    have h2 : Tendsto (fun n => ‖deriv (F n) z₀‖) (l : Filter ℕ) (𝓝 (sSup S)) := by
      simp_rw [hFu]; exact hu.mono_left hl
    exact tendsto_nhds_unique h1 h2
  have hd0 : deriv f z₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; linarith
  have hfinj : InjOn f Ω :=
    hurwitz_injOn hΩ hUc (fun n => (hF n).1) (fun n => (hF n).2.1) hconv hz₀ hd0
  have hfz₀ : f z₀ = 0 := by
    have h1 : Tendsto (fun n => F n z₀) (l : Filter ℕ) (𝓝 (f z₀)) := hconv.tendsto_at hz₀
    have h2 : Tendsto (fun n => F n z₀) (l : Filter ℕ) (𝓝 0) := by
      simp_rw [(hF _).2.2.2]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hfle : ∀ z ∈ Ω, ‖f z‖ ≤ 1 := by
    intro z hz
    have h1 : Tendsto (fun n => ‖F n z‖) (l : Filter ℕ) (𝓝 ‖f z‖) :=
      (hconv.tendsto_at hz).norm
    exact le_of_tendsto' h1 fun n => (mem_ball_zero_iff.1 ((hF n).2.2.1 hz)).le
  have hmaps : MapsTo f Ω (ball 0 1) := by
    have hopen : IsOpen (f '' Ω) := isOpen_image_of_injOn hΩ hUc hfd hfinj subset_rfl hΩ
    have hsub : f '' Ω ⊆ closedBall 0 1 := by
      rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.2 (hfle z hz)
    have := hopen.subset_interior_iff.2 hsub
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at this
    exact fun z hz => this ⟨z, hz, rfl⟩
  refine ⟨f, ⟨hfd, hfinj, hmaps, hfz₀⟩, fun g hg => ?_⟩
  rw [hnorm]
  exact le_csSup hSbdd ⟨g, hg, rfl⟩
