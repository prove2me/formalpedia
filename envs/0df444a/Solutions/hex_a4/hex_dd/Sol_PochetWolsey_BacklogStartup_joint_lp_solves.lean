-- Prove2me | solution 1 for PochetWolsey.BacklogStartup.joint_lp_solves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:59:57.868675+00:00
-- url     : https://prove2.me/submissions/ebe8c905-93ae-4642-8547-d907e887eb5f

import Mathlib
import Definitions.hex_82.hex_4d.Def_PochetWolsey_BacklogStartup_JointModel
import Theorems.hex_f3.hex_13.Thm_PochetWolsey_BacklogStartup_joint_feasible_lifts
import Theorems.hex_9a.hex_9b.Thm_PochetWolsey_BacklogStartup_joint_extended_integral_domination

open PochetWolsey.BacklogStartup

theorem solution {n : ℕ} (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1) (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ t, 0 ≤ d t) (M : ℝ) (hM : demandSum d 1 n ≤ M)
    (c : JointCosts n) (hc : c.WagnerWhitin) :
    ∃ p ∈ JointFeasible y0 d M, ∃ v ∈ JointExtended y0 d,
      jointCost c p = jointCost c v.point ∧
      (∀ p' ∈ JointFeasible y0 d M, jointCost c p ≤ jointCost c p') ∧
      (∀ v' ∈ JointExtended y0 d, jointCost c v.point ≤ jointCost c v'.point) := by
  obtain ⟨F, hFfin, hFne, hFX, hdom⟩ := joint_extended_integral_domination y0 hy0 d hd M hM
  obtain ⟨p, hpF, hpmin⟩ := Set.exists_min_image F (jointCost c) hFfin hFne
  have hpX := hFX hpF
  obtain ⟨a, b, hv⟩ := joint_feasible_lifts y0 hy0 d hd M p hpX
  refine ⟨p, hpX, ⟨p, a, b⟩, hv, rfl, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨a', b', hv'⟩ := joint_feasible_lifts y0 hy0 d hd M p' hp'
    obtain ⟨q, hqF, hq⟩ := hdom c hc _ hv'
    exact (hpmin q hqF).trans hq
  · intro v' hv'
    obtain ⟨q, hqF, hq⟩ := hdom c hc v' hv'
    exact (hpmin q hqF).trans hq
