-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.div_e_limit_of_positive_coes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:42:15.018614+00:00
-- url     : https://prove2.me/submissions/887a6e9d-712f-4921-9b76-ba77c6d846bb

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

open Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (N d : ℕ → ℝ) (u : ℝ) (D : EReal) (hD : 0 < D)
    (hN : Tendsto N atTop (𝓝 u))
    (hd : Tendsto (fun n => (d n : EReal)) atTop (𝓝 D)) :
    Tendsto (fun n => N n / d n) atTop (𝓝 (divE u D)) := by
  by_cases h : D = ⊤
  · have H : Tendsto d atTop atTop := by
      apply tendsto_atTop.2
      intro b
      rw [h] at hd
      filter_upwards [(tendsto_order.1 hd).1 (b : EReal) (EReal.coe_lt_top b)] with n hn
      exact (EReal.coe_lt_coe_iff.mp hn).le
    simpa [divE,h,div_eq_mul_inv] using hN.mul (tendsto_inv_atTop_zero.comp H)
  · have hb : D ≠ ⊥ := ne_of_gt ((show (⊥ : EReal) ≤ 0 from bot_le).trans_lt hD)
    have H := (EReal.tendsto_toReal h hb).comp hd
    have H' : Tendsto d atTop (𝓝 D.toReal) := by simpa [Function.comp_def] using H
    have hne : D.toReal ≠ 0 := by
      have hh := EReal.coe_toReal h hb
      intro he
      rw [he,EReal.coe_zero] at hh
      exact hD.ne hh
    rw [divE,if_neg h]
    exact hN.div H' hne
