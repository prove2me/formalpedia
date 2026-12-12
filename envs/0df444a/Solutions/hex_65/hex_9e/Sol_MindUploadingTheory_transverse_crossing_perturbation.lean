-- Prove2me | solution 1 for MindUploadingTheory.transverse_crossing_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:37:25.837687+00:00
-- url     : https://prove2.me/submissions/4c2ff7b0-dc53-479b-ab58-14abd222d278

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

theorem solution
    (f g df : ℝ → ℝ) (a b ε v : ℝ)
    (hab : a < b) (hε : 0 < ε) (hv : 0 < v)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hslope : ∀ t ∈ Set.Icc a b, v ≤ df t)
    (hg : ContinuousOn g (Set.Icc a b))
    (hclose : ∀ t ∈ Set.Icc a b, |g t - f t| ≤ ε)
    (ha : f a < -ε) (hb : ε < f b) :
    (∃! t : ℝ, t ∈ Set.Icc a b ∧ f t = 0) ∧
    (∃ s : ℝ, s ∈ Set.Icc a b ∧ g s = 0) ∧
    (∀ t s : ℝ, t ∈ Set.Icc a b → s ∈ Set.Icc a b →
      f t = 0 → g s = 0 → |s - t| ≤ ε / v) := by
  have hfc : ContinuousOn f (Set.Icc a b) := HasDerivAt.continuousOn hf
  have hdf : ∀ x ∈ interior (Set.Icc a b), v ≤ deriv f x := by
    intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hslope x (interior_subset hx)
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hfc
    (fun x hx => hv.trans_le (hdf x hx))
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) :=
    fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hinc := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hfc hdiff hdf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab.le hfc
      (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
    exact ⟨t, ⟨ht, heq⟩, fun y hy => hmono.injOn hy.1 ht (hy.2.trans heq.symm)⟩
  · have hleft := (abs_le.mp (hclose a ⟨le_rfl, hab.le⟩)).2
    have hright := (abs_le.mp (hclose b ⟨hab.le, le_rfl⟩)).1
    exact intermediate_value_Icc hab.le hg
      (show (0 : ℝ) ∈ Set.Icc (g a) (g b) from ⟨by linarith, by linarith⟩)
  · intro t s ht hs ht0 hs0
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hclose s hs)
    apply (le_div_iff₀ hv).2
    rcases le_total t s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hinc t ht s hs h]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hinc s hs t ht h]
