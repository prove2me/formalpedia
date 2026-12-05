-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.largest_root_discount_right_continuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:40.492321+00:00
-- url     : https://prove2.me/submissions/205c1514-0c74-4fdd-a79e-2dc74df62a9f

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter Set Topology

/-- The largest selected right root is right-continuous in its discount parameter. -/
theorem solution (ψ φ : ℝ → ℝ)
    (hR : ∀ q : ℝ, 0 ≤ q → 0 ≤ φ q ∧ ψ (φ q) = q)
    (hD : ∀ q : ℝ, 0 ≤ q → ∀ β : ℝ, 0 ≤ β → (φ q < β ↔ q < ψ β))
    (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun h : ℝ => φ (h+p)) (𝓝[>] (0 : ℝ)) (𝓝 (φ p)) := by
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hId : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hShift : Tendsto (fun h : ℝ => h+p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa using hId.add (tendsto_const_nhds (x := p))
  have hAbove (h : ℝ) (hh : 0 < h) : φ p < φ (h+p) := by
    have hq : 0 ≤ h+p := by linarith
    by_contra! hn
    rcases eq_or_lt_of_le hn with he | he
    · have h := (hR (h+p) hq).2
      rw [he, (hR p hp).2] at h
      linarith
    · have h := (hD (h+p) hq (φ p) (hR p hp).1).mp he
      rw [(hR p hp).2] at h
      linarith

  apply tendsto_order.2
  refine ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hPos] with h hh
    exact ha.trans (hAbove h hh)
  · intro b hb
    have hb0 : 0 ≤ b := (hR p hp).1.trans hb.le
    have hPb : p < ψ b := (hD p hp b hb0).mp hb
    filter_upwards [hShift.eventually (Iio_mem_nhds hPb), hPos] with h hh hpos
    exact (hD (h+p) (by linarith) b hb0).mpr hh
