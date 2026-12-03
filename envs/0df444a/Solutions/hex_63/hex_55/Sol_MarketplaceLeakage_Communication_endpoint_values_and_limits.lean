-- Prove2me | solution 1 for MarketplaceLeakage.Communication.endpoint_values_and_limits
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:30.783282+00:00
-- url     : https://prove2.me/submissions/8cadffc5-fcf7-4d28-8eba-751456a254ff

import Definitions.hex_25.hex_87.Def_MarketplaceLeakage_Communication_piH
import Definitions.hex_a9.hex_75.Def_MarketplaceLeakage_Communication_piL
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Topology MarketplaceLeakage.Communication
theorem solution {q v c : ℝ} (hc : 0 < c) (hcv : c < v) (hq0 : 0 < q)
    (hq1 : q < 1) (hqv : c < q * v) :
    piH q v c 0 = 0 ∧ piL q v c 0 = q * v - c ∧ 0 < q * v - c ∧
      Tendsto (piH q v c) (𝓝[<] 1) (𝓝 (q * (v - c))) ∧ 0 < q * (v - c) ∧
      Tendsto (piL q v c) (𝓝[<] 1) atBot := by
  have hid : Tendsto (fun η : ℝ => η) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : 0 < v := lt_trans hc hcv
  have hhigh : Tendsto (piH q v c) (𝓝[<] 1) (𝓝 (q * (v - c))) := by
    change Tendsto (fun η : ℝ => η * q * (v - c)) (𝓝[<] 1) (𝓝 (q * (v - c)))
    simpa only [one_mul] using (hid.mul_const q).mul_const (v - c)
  refine ⟨by simp [piH], by simp [piL], sub_pos.mpr hqv,
    hhigh, mul_pos hq0 (sub_pos.mpr hcv), ?_⟩
  have hden : Tendsto (fun η : ℝ => 1 - η) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · refine eventually_nhdsWithin_of_forall ?_
      intro η hη
      change 0 < (1 : ℝ) - η
      exact sub_pos.mpr hη
  have hnum : Tendsto (fun η : ℝ => (1 - (2 - q) * η) * q * v) (𝓝[<] 1)
      (𝓝 ((1 - (2 - q) * 1) * q * v)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)).mul_const q).mul_const v
  have hnumneg : (1 - (2 - q) * 1) * q * v < 0 := by
    have hcoeff : 1 - (2 - q) * 1 < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff hq0) hv
  have hquot : Tendsto (fun η : ℝ => (1 - (2 - q) * η) * q * v / (1 - η))
      (𝓝[<] 1) atBot := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      Filter.Tendsto.neg_mul_atTop hnumneg hnum hden.inv_tendsto_nhdsGT_zero
  have hinner : Tendsto (fun η : ℝ => (1 - (2 - q) * η) * q * v / (1 - η) - c)
      (𝓝[<] 1) atBot := by
    simpa only [sub_eq_add_neg] using
      hquot.atBot_add (tendsto_const_nhds (x := -c))
  have hfactor : Tendsto (fun η : ℝ => 1 - η + η * q) (𝓝[<] 1) (𝓝 q) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).add (hid.mul_const q)
  exact Filter.Tendsto.pos_mul_atBot hq0 hfactor hinner
