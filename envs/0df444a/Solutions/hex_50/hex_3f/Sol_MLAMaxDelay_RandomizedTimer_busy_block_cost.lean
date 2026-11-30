-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.busy_block_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:46:06.243376+00:00
-- url     : https://prove2.me/submissions/32787c8d-a280-47e9-98d5-f23315444b9e

import Theorems.hex_88.hex_40.Thm_MLAMaxDelay_RandomizedTimer_rc_busy_block_cost_ge

open MLAMaxDelay.RandomizedTimer

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let J := positiveInput T I
    let P := timerBlocks T J θ
    Feasible T J (timerServices T J θ) ∧
    (∀ k : ℕ, k < P.length →
      ∃ b : TimedBatch, P[k]? = some b ∧ lastArrival J b.batch ≤ b.time ∧
        ∃ e : Service V × Finset ℕ × ℝ,
          (trace T J (timerServices T J θ))[k]? = some e ∧
          e.2.1 = b.batch ∧ e.2.2 =
            optimumReal T (restrictInput J b.batch) + θ * kappa T J b.batch) ∧
    P = (greedyPartition T J θ).map (fun b =>
      ⟨intervalRequests J b.1 b.2, epochTime J b.1 + intervalH T J θ b.1 b.2⟩) ∧
    WeaklyGreedy T J θ 0 (epochs J).length (greedyPartition T J θ) ∧
    StrictCuts T J θ (greedyPartition T J θ) :=
  rc_busy_block_cost_ge T I θ hθ0
