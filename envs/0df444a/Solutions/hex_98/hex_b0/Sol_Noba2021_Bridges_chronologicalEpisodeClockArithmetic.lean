-- Prove2me | solution 1 for Noba2021.Bridges.chronologicalEpisodeClockArithmetic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:54:38.555177+00:00
-- url     : https://prove2.me/submissions/4b20d10d-57c2-42d7-8696-af371b28b0fd

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (s : ℝ≥0) (δ T : WithTop ℝ≥0) (hT : T=(s:WithTop ℝ≥0)+δ) :
    (∀ u : ℝ≥0, s≤u → (u:WithTop ℝ≥0)<T → ((u-s:ℝ≥0):WithTop ℝ≥0)<δ) ∧
    (∀ v : ℝ≥0, T=(v:WithTop ℝ≥0) →
      ∃ d : ℝ≥0, δ=(d:WithTop ℝ≥0) ∧ v=s+d) := by
  cases δ with
  | top =>
    have h : T=⊤ := by rw [hT,add_top]
    exact ⟨fun u _ _ => WithTop.coe_lt_top _,fun v hv => (WithTop.coe_ne_top (h.symm.trans hv).symm).elim⟩
  | coe d =>
    have H : T=((s+d:ℝ≥0):WithTop ℝ≥0) := by rw [hT,WithTop.coe_add]
    refine ⟨?_,?_⟩
    · intro u hs hu
      rw [H] at hu
      have hh := WithTop.coe_lt_coe.mp hu
      apply WithTop.coe_lt_coe.mpr
      exact (tsub_lt_iff_right hs).mpr (by simpa only [add_comm] using hh)
    · intro v hv
      exact ⟨d,rfl,WithTop.coe_injective (hv.symm.trans H)⟩
