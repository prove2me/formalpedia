-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.largestRootRightContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:54:20.622961+00:00
-- url     : https://prove2.me/submissions/168079cf-87d7-49c1-aa08-180ee239be87

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- If each positive-rate largest root separates the positive transform
domain, then it approaches a base root continuously from above on the
right. This applies at a positive critical Esscher rate and at q=0. -/
theorem solution (ψ Φ : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ ψ c)
    (hAbove : ∀ b : ℝ, c < b → ψ c < ψ b)
    (hRoot : ∀ q : ℝ, 0 < q → ψ (Φ q) = q)
    (hCut : ∀ q b : ℝ, 0 < q → 0 ≤ b → (Φ q < b ↔ q < ψ b)) :
    Tendsto (fun h : ℝ => Φ (h+ψ c)) (𝓝[>] 0) (𝓝 c) ∧
      ∀ h : ℝ, 0 < h → c < Φ (h+ψ c) ∧ ψ (Φ (h+ψ c)) = h+ψ c := by
  have hIn (h : ℝ) (hh : 0 < h) : c < Φ (h+ψ c) ∧ ψ (Φ (h+ψ c)) = h+ψ c := by
    have hp : 0 < h+ψ c := add_pos_of_pos_of_nonneg hh hq
    have hhR : ψ (Φ (h+ψ c)) = h+ψ c := hRoot _ hp
    refine ⟨lt_of_le_of_ne (le_of_not_gt fun hz => ?_) (fun hz => ?_), hhR⟩
    · have hlt := (hCut _ c hp hc).mp hz
      linarith
    · rw [← hz] at hhR
      linarith
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,hIn⟩
  · intro b hb
    have hPos : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0 := self_mem_nhdsWithin
    exact hPos.mono fun h hh => hb.trans (hIn h hh).1
  · intro b hb
    have hδ : 0 < ψ b - ψ c := sub_pos.mpr (hAbove b hb)
    have hHi : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Iio (ψ b-ψ c) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ)
    have hPos : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0 := self_mem_nhdsWithin
    filter_upwards [hHi,hPos] with h hh hh₀
    exact (hCut _ b (add_pos_of_pos_of_nonneg hh₀ hq) (hc.trans hb.le)).mpr (lt_sub_iff_add_lt.mp hh)
