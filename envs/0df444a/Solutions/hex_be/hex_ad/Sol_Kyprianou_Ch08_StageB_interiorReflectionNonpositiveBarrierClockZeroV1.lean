-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.interiorReflectionNonpositiveBarrierClockZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:46:41.331185+00:00
-- url     : https://prove2.me/submissions/667184aa-dcaa-4712-9fcb-e25d8aac9f5d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hcd : ∀ᵐ w ∂P, IsCadlag (fun t => X t w))
    (hstart : ∀ w, X 0 w = 0) (x a : ℝ) (hx : 0 < x) (ha : a ≤ 0) :
    reflectedInfExit X x a =ᵐ[P] fun _ => 0 := by
  filter_upwards [hcd] with w hw
  have hpos : a < X 0 w + x := by rw [hstart, zero_add]; exact ha.trans_lt hx
  let V := fun t : ℝ≥0 => X t w + x
  have hV : ContinuousWithinAt V (Ioi (0 : ℝ≥0)) 0 :=
    (((hw 0).1).add continuousWithinAt_const).mono Ioi_subset_Ici_self
  have hE : {u : ℝ≥0 | a < V u} ∈ 𝓝[>] (0 : ℝ≥0) := hV.tendsto (Ioi_mem_nhds hpos)
  have hbound (t : ℝ≥0) : V t ≤ reflectAtInf X x t w := by
    change X t w + x ≤ X t w - min _ (-x)
    have h := min_le_right (runningInf X t w) (-x)
    linarith
  apply le_antisymm _ bot_le
  by_contra h
  obtain ⟨v, hv, hv'⟩ := exists_between (lt_of_not_ge h)
  cases v with
  | top => exact (not_lt_of_ge le_top hv').elim
  | coe v =>
    obtain ⟨d, hd, hsub⟩ :=
      (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (WithTop.coe_lt_coe.mp hv)).1 hE
    obtain ⟨u, hu, hud⟩ := exists_between hd.1
    have hcross := (hsub ⟨hu, hud⟩).trans_le (hbound u)
    have hClock : reflectedInfExit X x a w ≤ (u : WithTop ℝ≥0) :=
      sInf_le ⟨u, hu, rfl, hcross⟩
    exact (not_lt_of_ge hClock) ((WithTop.coe_lt_coe.mpr (hud.trans_le hd.2)).trans hv')
