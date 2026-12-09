-- Prove2me | solution 1 for Noba2021.Bridges.discountContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:04:37.841947+00:00
-- url     : https://prove2.me/submissions/a9743783-8c6f-4ddc-b892-481d6c65c92e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0 < q) :
    @Continuous ℝ≥0∞ ℝ _ _ (fun t => disc q t) := by
  have H (t : ℝ≥0∞) : disc q t = if t=⊤ then 0 else Real.exp (-q*t.toReal) := rfl
  have hDq := Noba2021.Bridges.discountedTwoExitOrder q hq.le
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = ⊤
  · subst t
    change Tendsto (fun u : ℝ≥0∞ => disc q u) (𝓝 ⊤) (𝓝 (disc q ⊤))
    have htop : disc q (⊤ : WithTop ℝ≥0) = 0 := rfl
    rw [htop]
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun u => hb.trans_le (hDq.2.1 u).1),?_⟩
    intro b hb
    have hex : Tendsto (fun r : ℝ => Real.exp (-q*r)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_mul,id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hq).2 (tendsto_id (x := atTop)))
    obtain ⟨T,hT,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hex.eventually (gt_mem_nhds hb))).exists
    let s := ENNReal.ofReal T
    have hs : s < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [lt_mem_nhds hs] with u hu
    have hh := hDq.1 hu.le
    have heq : disc q s = Real.exp (-q*T) := by
      rw [H,if_neg hs.ne,ENNReal.toReal_ofReal hT.le]
    exact hh.trans_lt (by rwa [heq])
  · change Tendsto (fun u : ℝ≥0∞ => disc q u) (𝓝 t) (𝓝 (disc q t))
    rw [H,if_neg ht]
    have hm : ContinuousAt (fun u : ℝ≥0∞ => Real.exp (-q*u.toReal)) t :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (ENNReal.continuousAt_toReal ht))
    refine hm.congr' ?_
    filter_upwards [gt_mem_nhds (lt_top_iff_ne_top.mpr ht)] with u hu
    rw [H,if_neg hu.ne]
