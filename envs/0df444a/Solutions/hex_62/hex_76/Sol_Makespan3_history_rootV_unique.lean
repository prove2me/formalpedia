-- Prove2me | solution 1 for Makespan3.history_rootV_unique
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T12:35:13.346135+00:00
-- url     : https://prove2.me/submissions/8d6824f2-6def-4364-bc20-ec3423b99a78

import Definitions.hex_99.hex_97.Def_Makespan3
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution : ∃! v : ℝ, Makespan3.RootV v := by
  let f : ℝ → ℝ := fun x => x^3 - x^2 - 2*x + 1
  have hc : Continuous f := by unfold f; fun_prop
  have hz : (0 : ℝ) ∈ Set.Ioo (f (446/1000)) (f (445/1000)) := by
    constructor <;> norm_num [f]
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Ioo' (by norm_num : (445:ℝ)/1000 ≤ 446/1000)
    hc.continuousOn hz
  refine ⟨v, ⟨hv.1, hv.2, hfv⟩, ?_⟩
  rintro w ⟨hw₁, hw₂, hw⟩
  have hv₁ := hv.1
  have hv₂ := hv.2
  change v^3 - v^2 - 2*v + 1 = 0 at hfv
  have hneg : w^2 + w*v + v^2 - w - v - 2 < 0 := by
    nlinarith [mul_pos (show 0 < w by linarith) (show 0 < 1-w by linarith),
      mul_pos (show 0 < v by linarith) (show 0 < 1-v by linarith),
      mul_pos (show 0 < w by linarith) (show 0 < 1-v by linarith)]
  have heq : (w - v) * (w^2 + w*v + v^2 - w - v - 2) = 0 := by
    calc
      _ = (w^3 - w^2 - 2*w + 1) - (v^3 - v^2 - 2*v + 1) := by ring
      _ = 0 := by rw [hw, hfv, sub_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hneg.ne)
