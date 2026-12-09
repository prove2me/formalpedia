-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.continuousAntitoneAcrossOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:50:41.391972+00:00
-- url     : https://prove2.me/submissions/50b02e17-bab5-4b0e-8334-9cf0c9062bc3

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set
noncomputable section
set_option autoImplicit false

theorem solution (l u : ℝ) (hl : l ≤ 0) (hu : 0 ≤ u)
    (F : ℝ → ℝ) (hFc : ContinuousOn F (Icc l u))
    (hD : ∀ s ∈ Ioo l u, s ≠ 0 → ∃ d ≤ 0, HasDerivAt F d s) :
    AntitoneOn F (Icc l u) := by
  have hn : AntitoneOn F (Icc l 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc l 0)
      (hFc.mono (Icc_subset_Icc_right hu)) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,hd,h⟩ := hD x ⟨hx.1,hx.2.trans_le hu⟩ hx.2.ne
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,hd,h⟩ := hD x ⟨hx.1,hx.2.trans_le hu⟩ hx.2.ne
      rwa [h.deriv]
  have hp : AntitoneOn F (Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (hFc.mono (Icc_subset_Icc_left hl)) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,hd,h⟩ := hD x ⟨hl.trans_lt hx.1,hx.2⟩ hx.1.ne'
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,hd,h⟩ := hD x ⟨hl.trans_lt hx.1,hx.2⟩ hx.1.ne'
      rwa [h.deriv]
  intro a ha b hb hab
  by_cases hb₀ : b ≤ 0
  · exact hn ⟨ha.1,hab.trans hb₀⟩ ⟨hb.1,hb₀⟩ hab
  by_cases ha₀ : 0 ≤ a
  · exact hp ⟨ha₀,ha.2⟩ ⟨(lt_of_not_ge hb₀).le,hb.2⟩ hab
  exact (hp ⟨le_rfl,hu⟩ ⟨(lt_of_not_ge hb₀).le,hb.2⟩ (lt_of_not_ge hb₀).le).trans
    (hn ⟨ha.1,(lt_of_not_ge ha₀).le⟩ ⟨hl,le_rfl⟩ (lt_of_not_ge ha₀).le)
