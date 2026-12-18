-- Prove2me | solution 1 for StationaryBipMatching.claim_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:49:06.81493+00:00
-- url     : https://prove2.me/submissions/ad7c123d-e2df-4054-8925-41d3ab71aa4e

import Theorems.hex_d7.hex_95.Thm_StationaryBipMatching_empirical_online_balance
import Theorems.hex_a7.hex_62.Thm_StationaryBipMatching_online_empirical_subset_capacity

open StationaryBipMatching DynStochMatching.Reward MeasureTheory Filter
open scoped ENNReal

theorem solution {m k : ℕ} (M : Market m k) : M.optOn ≤ M.tlpOnValue := by
  classical
  apply iSup_le
  rintro ⟨π,hπ⟩
  refine liminf_le_of_frequently_le ?_
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  by_cases hn : 0 < m+k
  · obtain ⟨x,he,hr,hnn,ha,hc,hv⟩ := empirical_online_balance M hn π hπ T hT
    have hx : M.onFeasible x := by
      refine ⟨⟨hr,?_,hnn,ha⟩,hc⟩
      intro j H
      simpa only [he] using online_empirical_subset_capacity M π hπ T hT j H
    rw [hv]
    exact le_iSup (fun x : {x : LPSol m k // M.onFeasible x} => (M.lpGain x.val : EReal)) ⟨x,hx⟩
  · obtain rfl : m=0 := by omega
    obtain rfl : k=0 := by omega
    let x : LPSol 0 0 := ⟨fun i => Fin.elim0 i,Fin.elim0⟩
    have hx : M.onFeasible x := ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
    have hn (ω l) : arrivalType M.toInstance.toMarkedPoissonData ω l = none := by
      cases h : arrivalType M.toInstance.toMarkedPoissonData ω l with
      | none => rfl
      | some i => exact Fin.elim0 i
    have zero (b : Bool) (ω) : accumulatedRewardPart M.toInstance π b T ω = 0 := by
      simp [accumulatedRewardPart,pairReward,hn]
    have hgoal := le_iSup (fun y : {x : LPSol 0 0 // M.onFeasible x} => (M.lpGain y.val : EReal)) ⟨x,hx⟩
    simpa [expectedReward,zero,Market.lpGain,Market.tlpOnValue] using hgoal
