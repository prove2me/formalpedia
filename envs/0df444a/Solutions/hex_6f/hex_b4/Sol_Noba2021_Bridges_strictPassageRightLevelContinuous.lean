-- Prove2me | solution 1 for Noba2021.Bridges.strictPassageRightLevelContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:54:02.472076+00:00
-- url     : https://prove2.me/submissions/696ea714-923d-4c77-a2d1-3e045569b113

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (a : ℝ) :
    Tendsto (fun b => (firstAbove (fun t (_ : Unit) => Y t) b () : WithTop ℝ≥0))
      (𝓝[>] a) (𝓝 (firstAbove (fun t (_ : Unit) => Y t) a () : WithTop ℝ≥0)) := by
  let A (b : ℝ) : Set (WithTop ℝ≥0) := {v | ∃ t : ℝ≥0, 0 < t ∧ b < Y t ∧ v = (t:WithTop ℝ≥0)}
  change Tendsto (fun b => sInf (A b)) (𝓝[>] a) (𝓝 (sInf (A a)))
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have H : ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a := self_mem_nhdsWithin
    filter_upwards [H] with b hb
    refine hl.trans_le (sInf_le_sInf ?_)
    rintro v ⟨t,ht,h,rfl⟩
    exact ⟨t,ht,(mem_Ioi.mp hb).trans h,rfl⟩
  · intro r hr
    obtain ⟨v,hv,hvr⟩ := sInf_lt_iff.mp hr
    obtain ⟨t,ht,hy,he⟩ := hv
    have H : ∀ᶠ b in 𝓝[>] a, b < Y t :=
      (show {b : ℝ | b < Y t} ∈ 𝓝 a from Iio_mem_nhds hy) |> nhdsWithin_le_nhds
    filter_upwards [H] with b hb
    exact (sInf_le (show v ∈ A b from ⟨t,ht,hb,he⟩)).trans_lt hvr
