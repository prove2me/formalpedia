-- Prove2me | solution 1 for MindUploadingTheory.mut33_channel_delay_matching_iff
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:06:17.071889+00:00
-- url     : https://prove2.me/submissions/5a5f4f03-1e15-4acc-a591-a0a6653661c6

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter

theorem solution {n : ℕ} (k : ℝ) (hk : 0 < k) (τ τref : Fin n → ℝ) :
    (∀ i : Fin n, ∀ h : ℝ → ℝ, Continuous h → h (-k*τ i) = h (-τref i)) ↔
      ∀ i : Fin n, τ i = τref i/k := by
  constructor
  · intro h i
    have ht := h i id continuous_id
    apply (eq_div_iff hk.ne').2
    change -k * τ i = -τref i at ht
    rw [neg_mul, neg_inj, mul_comm] at ht
    exact ht
  · intro h i f _
    apply congrArg f
    rw [neg_mul, mul_comm k, (eq_div_iff hk.ne').mp (h i)]
