-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_maximum_upper_semicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:28:58.75562+00:00
-- url     : https://prove2.me/submissions/6246c526-ea04-4482-a4ad-1bc65c0f9e90

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F : ℝ → ℝ) (L : ℝ)
    (hC : UpperSemicontinuousOn F (Ici 0))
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
  have hC' : UpperSemicontinuousOn F (Icc 0 B) := hC.mono (fun _ hy => hy.1)
  obtain ⟨p,hp,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨x,hxI⟩ isCompact_Icc hC'
  have hxp : F x ≤ F p := hmax hxI
  have hmaxAll (y : ℝ) (hy : 0 ≤ y) : F y ≤ F p := by
    by_cases h : y ≤ B
    · exact hmax ⟨hy,h⟩
    · exact (hR y ((le_max_left R x).trans (lt_of_not_ge h).le)).le.trans hxp
  have hpM : p ∈ M := ⟨hp.1, hmaxAll⟩
  have hM : M = Ici 0 ∩ F ⁻¹' Ici (F p) := by
    ext y
    change (0 ≤ y ∧ ∀ z ≥ (0 : ℝ), F z ≤ F y) ↔ (0 ≤ y ∧ F p ≤ F y)
    exact ⟨fun h => ⟨h.1,h.2 p hp.1⟩,
      fun h => ⟨h.1,fun z hz => (hmaxAll z hz).trans h.2⟩⟩
  have hClosed : IsClosed M := by
    rw [hM]
    have hclosed : IsClosed ((fun y : Ici (0 : ℝ) => F y) ⁻¹' Ici (F p)) :=
      (upperSemicontinuousOn_iff_restrict.2 hC).isClosed_preimage (F p)
    have h := (isClosed_Ici.isClosedEmbedding_subtypeVal).isClosedMap _ hclosed
    convert h using 1
    ext y
    simp [and_comm]
  have hBdd : BddAbove M := ⟨B, by
    intro y hy
    by_contra! h
    exact (not_lt_of_ge ((show y ∈ M from hy).2 x hx)) (hR y ((le_max_left R x).trans h.le))⟩
  exact ⟨hClosed.csSup_mem ⟨p,hpM⟩ hBdd, fun y hy => le_csSup hBdd hy⟩
