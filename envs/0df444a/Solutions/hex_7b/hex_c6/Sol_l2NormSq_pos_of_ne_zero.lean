-- Prove2me | solution 1 for l2NormSq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:14:31.120444+00:00
-- url     : https://prove2.me/submissions/a2e74d7a-f4fd-4bb3-a7e1-f3b3820bcba4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Metric
theorem _root_.solution {u : ℂ → ℝ} (hu : Continuous u) (hne : u ≠ 0) :
    0 < l2NormSq u := by
  obtain ⟨z, hz⟩ : ∃ z, u z ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  unfold l2NormSq
  have hm : Measurable fun x => ‖u x‖ₑ ^ 2 := by fun_prop
  rw [lintegral_pos_iff_support hm]
  have : Function.support (fun x => ‖u x‖ₑ ^ 2) = {x | u x ≠ 0} := by
    ext x; simp
  rw [this]
  exact (isOpen_ne_fun hu continuous_const).measure_pos volume ⟨z, hz⟩
