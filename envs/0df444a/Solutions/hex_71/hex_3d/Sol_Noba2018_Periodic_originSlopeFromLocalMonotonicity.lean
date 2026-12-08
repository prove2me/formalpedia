-- Prove2me | solution 1 for Noba2018.Periodic.originSlopeFromLocalMonotonicity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:14:38.343827+00:00
-- url     : https://prove2.me/submissions/271eed22-1600-4b69-8619-c0bcb70a3d4e

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology _root_.Classical
noncomputable section
set_option autoImplicit false

/-- The right derivative and right secant have the same extended-real liminf
when the derivative is monotone or antitone on an initial open interval. -/
theorem solution (W : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ContinuousOn W (Ici 0))
    (hd : ∀ x > 0, DifferentiableAt ℝ W x)
    (hm : MonotoneOn (deriv W) (Ioo 0 a) ∨ AntitoneOn (deriv W) (Ioo 0 a)) :
    derivZeroPlus W = rightSlopeZero W := by
  let D (x : ℝ) : EReal := ((deriv W x : ℝ) : EReal)
  let S (x : ℝ) : EReal := (((W x-W 0)/x : ℝ) : EReal)
  have hb : (Ioo 0 a).Nonempty := ⟨a/2,half_pos ha,half_lt_self ha⟩
  have hlim : ∃ c : EReal, Tendsto D (𝓝[>] (0:ℝ)) (𝓝 c) := by
    rcases hm with hm | hm
    · have hDm : MonotoneOn D (Ioo 0 a) := fun _ hx _ hy hxy => EReal.coe_le_coe_iff.mpr (hm hx hy hxy)
      exact ⟨_,MonotoneOn.tendsto_nhdsWithin_Ioo_right hb hDm (OrderBot.bddBelow _)⟩
    · have hDm : AntitoneOn D (Ioo 0 a) := fun _ hx _ hy hxy => EReal.coe_le_coe_iff.mpr (hm hx hy hxy)
      exact ⟨_,AntitoneOn.tendsto_nhdsWithin_Ioo_right hb hDm (OrderTop.bddAbove _)⟩
  obtain ⟨L,hL⟩ := hlim
  have hM (x : ℝ) (hx : 0 < x) : ∃ ξ ∈ Ioo 0 x, deriv W ξ = (W x-W 0)/x := by
    have H := exists_deriv_eq_slope W hx (hc.mono Icc_subset_Ici_self)
      (fun y hy => (hd y hy.1).differentiableWithinAt)
    simpa only [sub_zero] using H
  choose ξ hξ hξD using hM
  let η (x : ℝ) := if hp : 0 < x then ξ x hp else 0
  have hη (x : ℝ) (hx : 0 < x) : η x ∈ Ioo 0 x := by simpa [η,hx] using hξ x hx
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have ht0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have htη : Tendsto η (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact squeeze_zero' (hp.mono fun x hx => (hη x hx).1.le)
        (hp.mono fun x hx => (hη x hx).2.le) ht0
    · exact hp.mono fun x hx => (hη x hx).1
  have hs : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    apply (hL.comp htη).congr'
    filter_upwards [hp] with x hx
    simpa [D,S,η,hx,Function.comp_apply] using hξD x hx
  exact hL.liminf_eq.trans hs.liminf_eq.symm

