-- Prove2me | solution 1 for MetricTSPSublinear.lemma_9_1_early_halt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:10.959083+00:00
-- url     : https://prove2.me/submissions/7a4f967a-e8c1-49a1-ad18-ebf9b268c605

import Mathlib

theorem solution (Kest KS K Mhat ε M : ℝ) (hM : 0 ≤ Mhat) (hε : 0 ≤ ε)
    (hcert : Kest ≤ KS) (hcor : KS ≤ K) (hhalt : (1 + ε) * Mhat / 2 < Kest) :
    0 ≤ Kest ∧ Kest ≤ K ∧ (M - K ≤ ε * M → (1 + ε) / 2 * Mhat ≤ Kest) := by
  have h0 : 0 ≤ (1 + ε) * Mhat / 2 := by positivity
  refine ⟨by linarith, by linarith, fun _ => ?_⟩
  have : (1 + ε) / 2 * Mhat = (1 + ε) * Mhat / 2 := by ring
  linarith
