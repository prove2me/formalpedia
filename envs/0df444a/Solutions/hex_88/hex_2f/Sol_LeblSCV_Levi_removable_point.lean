-- Prove2me | solution 1 for LeblSCV.Levi.removable_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:22:10.039948+00:00
-- url     : https://prove2.me/submissions/e93f4553-cd4b-4988-9a66-2dd9a82c3fe8

import Theorems.hex_c5.hex_8f.Thm_LeblSCV_Hartogs_hartogs_phenomenon
import Mathlib
open Set Metric Filter Topology

theorem solution {n : ℕ} (hn : 2 ≤ n) (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (p : Fin n → ℂ) (hp : p ∈ U) (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f (U \ {p})) :
    ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn F f (U \ {p}) := by
  classical
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU p hp
  let e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ) := OpenPartialHomeomorph.univBall p r
  have hzero : e 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  have htarget : e.target = ball p r := OpenPartialHomeomorph.univBall_target p hr
  have hsrc (x : Fin n → ℂ) : x ∈ e.source := by simp [e]
  have rank : 1 < Module.rank ℝ (Fin n → ℂ) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega
  have himg : e '' ({0} : Set (Fin n → ℂ))ᶜ = ball p r \ {p} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨htarget ▸ e.map_source (hsrc x), ?_⟩
      intro h
      exact hx (e.injOn (hsrc x) (hsrc 0) ((show e x = p from h).trans hzero.symm))
    · rintro ⟨hy,hyp⟩
      have ht : y ∈ e.target := htarget.symm ▸ hy
      refine ⟨e.symm y, ?_, e.right_inv ht⟩
      intro h
      exact hyp ((e.right_inv ht).symm.trans ((congrArg e (show e.symm y = 0 from h)).trans hzero))
  have hc : IsConnected (ball p r \ {p}) := himg ▸ (isConnected_compl_singleton_of_one_lt_rank rank 0).image e (OpenPartialHomeomorph.continuous_univBall p r).continuousOn
  have hball := Metric.mem_ball_self hr (x := p)
  obtain ⟨g,hg,hagree,_⟩ := LeblSCV.Hartogs.hartogs_phenomenon hn isOpen_ball (isConnected_ball hr) isCompact_singleton (singleton_subset_iff.mpr hball) hc (hf.mono (sdiff_subset_sdiff_left hsub))
  let F := fun x => if x = p then g x else f x
  refine ⟨F, ?_, fun x hx => if_neg (show x ≠ p from hx.2)⟩
  intro x hx
  by_cases hxp : x = p
  · subst x
    apply DifferentiableAt.differentiableWithinAt
    apply (hg.differentiableAt (isOpen_ball.mem_nhds hball)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy
    by_cases h : y = p
    · simp [F,h]
    · exact (if_neg h).trans (hagree ⟨hy,h⟩).symm
  · apply DifferentiableAt.differentiableWithinAt
    apply (hf.differentiableAt ((hU.sdiff isClosed_singleton).mem_nhds ⟨hx,hxp⟩)).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hxp] with y hy
    exact if_neg hy
