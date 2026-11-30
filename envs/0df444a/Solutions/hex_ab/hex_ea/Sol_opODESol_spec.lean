-- Prove2me | solution 1 for opODESol_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:42:45.405012+00:00
-- url     : https://prove2.me/submissions/fb4acfc6-1191-4385-806a-be75ab223719

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
theorem _root_.solution {C : ℝ → L2N →L[ℂ] L2N} {T : Set ℝ}
    (h : ∃ W : ℝ → L2N →L[ℂ] L2N, W 0 = 1 ∧ ∀ t ∈ T, HasDerivWithinAt W (C t * W t) T t) :
    opODESol C T 0 = 1 ∧
      ∀ t ∈ T, HasDerivWithinAt (opODESol C T) (C t * opODESol C T t) T t := by
  unfold opODESol
  rw [dif_pos h]
  exact h.choose_spec
