-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_maximum_of_finite_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:59:32.307305+00:00
-- url     : https://prove2.me/submissions/eb5af8d4-fb5f-4275-b134-c6d62c9af396

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F : ℝ → ℝ) (L : ℝ)
    (hC : ContinuousOn F (Ici 0))
    (hF : Tendsto F atTop (𝓝 L))
    (hcross : ∃ x ≥ (0 : ℝ), L < F x) :
    let M := {x : ℝ | 0 ≤ x ∧ ∀ y ≥ (0 : ℝ), F y ≤ F x}
    IsGreatest M (sSup M) := by
  let M := {x : ℝ | 0 ≤ x ∧ ∀ y ≥ (0 : ℝ), F y ≤ F x}
  obtain ⟨x,hx,hxL⟩ := hcross
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hF (Iio_mem_nhds hxL))
  let B := max R x
  have hxB : x ≤ B := le_max_right _ _
  have hxI : x ∈ Icc 0 B := ⟨hx,hxB⟩
  have hC' : ContinuousOn F (Icc 0 B) := hC.mono (fun _ hy => hy.1)
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hxI⟩ hC'
  have hxp : F x ≤ F p := hmax hxI
  have hmaxAll (y : ℝ) (hy : 0 ≤ y) : F y ≤ F p := by
    by_cases h : y ≤ B
    · exact hmax ⟨hy,h⟩
    · exact (hR y ((le_max_left R x).trans (lt_of_not_ge h).le)).le.trans hxp
  have hpM : p ∈ M := ⟨hp.1, hmaxAll⟩
  have hM : M = Ici 0 ∩ F ⁻¹' {F p} := by
    ext y
    change (0 ≤ y ∧ ∀ z ≥ (0 : ℝ), F z ≤ F y) ↔ (0 ≤ y ∧ F y = F p)
    exact ⟨fun h => ⟨h.1,le_antisymm (hmaxAll y h.1) (h.2 p hp.1)⟩,
      fun h => ⟨h.1,fun z hz => h.2 ▸ hmaxAll z hz⟩⟩
  have hClosed : IsClosed M := by
    rw [hM]
    exact hC.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hBdd : BddAbove M := ⟨B, by
    intro y hy
    by_contra! h
    exact (not_lt_of_ge ((show y ∈ M from hy).2 x hx)) (hR y ((le_max_left R x).trans h.le))⟩
  exact ⟨hClosed.csSup_mem ⟨p,hpM⟩ hBdd, fun y hy => le_csSup hBdd hy⟩
