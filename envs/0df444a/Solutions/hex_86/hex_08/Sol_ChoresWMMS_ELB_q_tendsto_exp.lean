-- Prove2me | solution 1 for ChoresWMMS.ELB.q_tendsto_exp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:58:53.498458+00:00
-- url     : https://prove2.me/submissions/d2f47413-254b-4e84-8753-c7c7723e5423

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open Filter Topology

theorem solution :
    Tendsto (fun t : ℕ => ChoresWMMS.ELB.q t) atTop (𝓝 (Real.exp 1)) := by
  have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  have h3 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 3) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := ((tendsto_const_nhds (x := (1:ℝ))).add h0).pow 3
    simpa using this
  have hdiv := h1.div h3 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos : (0:ℝ) < 1 + 1 / (n : ℝ) := by positivity
  unfold ChoresWMMS.ELB.q ChoresWMMS.ELB.g
  rw [Pi.div_apply, div_eq_iff (pow_ne_zero 3 hpos.ne'), ← pow_add, Nat.sub_add_cancel hn]
