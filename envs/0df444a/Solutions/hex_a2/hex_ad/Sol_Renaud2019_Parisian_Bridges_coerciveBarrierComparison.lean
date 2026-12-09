-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.coerciveBarrierComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:44.277293+00:00
-- url     : https://prove2.me/submissions/a4d9c90b-35d2-4707-ba1d-5628c7a20974

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hCont : ContinuousOn g (Ici 0)) (hCoercive : Tendsto g atTop atTop)
    (hStrict : StrictConvexOn ℝ (Ici 0) g)
    (hAbove : StrictMonoOn g (Ioi c)) :
    let S := {b : ℝ | 0 ≤ b ∧ ∀ x ≥ (0 : ℝ), g b ≤ g x}
    IsGreatest S (sSup S) ∧ 0 ≤ sSup S ∧ sSup S ≤ c := by
  let S := {b : ℝ | 0 ≤ b ∧ ∀ x ≥ (0 : ℝ), g b ≤ g x}
  have eventuallyLarge := (tendsto_atTop.1 hCoercive) (g 0+1)
  obtain ⟨R, hR⟩ := eventually_atTop.1 eventuallyLarge
  let R' := max R 0
  have hn : (Icc (0 : ℝ) R').Nonempty := ⟨0, le_rfl, le_max_right _ _⟩
  obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn hn (hCont.mono Icc_subset_Ici_self)
  have hmin' : IsMinOn g (Ici (0 : ℝ)) b := by
    intro x hx
    by_cases h : x ≤ R'
    · exact hmin ⟨hx, h⟩
    · have hRX : R ≤ x := (le_max_left R 0).trans (lt_of_not_ge h).le
      have hB : g b ≤ g 0 := hmin (show 0 ∈ Icc (0 : ℝ) R' from ⟨le_rfl, le_max_right _ _⟩)
      have hX := hR x hRX
      exact hB.trans (by linarith)
  have hSb : b ∈ S := ⟨hb.1, fun x hx => hmin' hx⟩
  have hG : IsGreatest S b := by
    refine ⟨hSb, ?_⟩
    intro x hx
    exact (hStrict.eq_of_isMinOn hmin' (fun y hy => hx.2 y hy) hb.1 hx.1).ge
  have hbc : b ≤ c := by
    by_contra! h
    let x := (b+c)/2
    have hcX : c < x := by dsimp [x]; linarith
    have hxB : x < b := by dsimp [x]; linarith
    exact not_lt_of_ge (hmin' (show x ∈ Ici (0 : ℝ) from hc.trans hcX.le))
      (hAbove hcX h hxB)
  change IsGreatest S (sSup S) ∧ 0 ≤ sSup S ∧ sSup S ≤ c
  rw [hG.csSup_eq]
  exact ⟨hG, hb.1, hbc⟩
