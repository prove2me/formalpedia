-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.derivativeZeroPlusRightLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:12.587459+00:00
-- url     : https://prove2.me/submissions/b97a4bd1-acac-40e8-9809-6c74453f444e

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

open Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hCv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hGreat : IsGreatest (classicalMinimisers W) (classicalBarrier W))
    (hStrict : StrictMonoOn (deriv W) (Ioi (classicalBarrier W))) :
    Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (derivZeroPlus W)) := by
  let c := classicalBarrier W
  let D (x : ℝ) : EReal := ((deriv W x : ℝ) : EReal)
  have hc : 0 ≤ c := hGreat.1.1
  have hl : ∃ a : ℝ, 0 < a ∧ (MonotoneOn (deriv W) (Ioo 0 a) ∨ AntitoneOn (deriv W) (Ioo 0 a)) := by
    rcases hc.eq_or_lt with hzero | hc'
    · obtain hz : c = 0 := hzero.symm
      refine ⟨1,zero_lt_one,Or.inl ?_⟩
      exact hStrict.monotoneOn.mono (show Ioo (0 : ℝ) 1 ⊆ Ioi c by rw [hz]; exact Ioo_subset_Ioi_self)
    · refine ⟨c,hc',Or.inr ?_⟩
      intro x hx y hy hxy
      rcases hxy.eq_or_lt with rfl | hxy'
      · exact le_rfl
      · have hlim := hGreat.1.2 y hy.1.le
        have hypos : 0 < y := hy.1
        have hcpos : 0 < classicalBarrier W := hc'
        rw [scaleDeriv, scaleDeriv, if_neg hcpos.ne', if_neg hypos.ne'] at hlim
        have hcy : deriv W c ≤ deriv W y := EReal.coe_le_coe_iff.mp hlim
        have hSlope := hCv.slope_mono_adjacent (x := x) (y := y) (z := c) hx.1 hc' hxy' hy.2
        have hUpper : (deriv W c-deriv W y)/(c-y) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcy) (sub_pos.mpr hy.2).le
        exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hxy')).mp (hSlope.trans hUpper))
  obtain ⟨a,ha,hm⟩ := hl
  have hb : (Ioo 0 a).Nonempty := ⟨a/2,half_pos ha,half_lt_self ha⟩
  have hlim : ∃ r : EReal, Tendsto D (𝓝[>] (0:ℝ)) (𝓝 r) := by
    rcases hm with hm | hm
    · have hDm : MonotoneOn D (Ioo 0 a) := fun _ hx _ hy hxy => EReal.coe_le_coe_iff.mpr (hm hx hy hxy)
      exact ⟨_,MonotoneOn.tendsto_nhdsWithin_Ioo_right hb hDm (OrderBot.bddBelow _)⟩
    · have hDm : AntitoneOn D (Ioo 0 a) := fun _ hx _ hy hxy => EReal.coe_le_coe_iff.mpr (hm hx hy hxy)
      exact ⟨_,AntitoneOn.tendsto_nhdsWithin_Ioo_right hb hDm (OrderTop.bddAbove _)⟩
  obtain ⟨r,H⟩ := hlim
  have hr : derivZeroPlus W = r := H.liminf_eq
  rwa [hr]
