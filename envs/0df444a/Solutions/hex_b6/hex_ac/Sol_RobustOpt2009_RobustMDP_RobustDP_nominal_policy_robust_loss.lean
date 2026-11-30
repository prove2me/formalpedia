-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.nominal_policy_robust_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:21:38.534456+00:00
-- url     : https://prove2.me/submissions/0f645d72-d012-4e8a-9307-e8ba61c8f446

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_9c.hex_eb.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (δ B : ℝ)
    (hsub : ∀ t i a, M0.rows t i a ⊆ M.rows t i a)
    (hclose : ∀ t i a, ∀ q ∈ M.rows t i a, ∃ p ∈ M0.rows t i a, ∑ j, |q j - p j| ≤ δ)
    (hB : ∀ s j, |Robust.robustValue M0 s j| ≤ B)
    (uN : Robust.Control n m N) (hN : Robust.Greedy M0 uN) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M t i ≤ Robust.policyValue M uN t i ∧
      Robust.policyValue M uN t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * (δ * B) := by
  have hopt := (RobustDP.robust_value_vs_policy_value M0).2.1 uN hN
  have hB' : ∀ s j, |Robust.policyValue M0 uN s j| ≤ B := by
    intro s j; rw [hopt s]; exact hB s j
  have up := (RobustDP.rows_perturbation M0 M hD δ B hclose).2 uN hB'
  have mono := (RobustDP.value_mono_rows M0 M hD hsub).1
  have low := (RobustDP.robust_value_vs_policy_value M).1
  intro t i
  refine ⟨low uN t i, ?_⟩
  have h1 := up t i
  rw [hopt t] at h1
  have h2 := mono t i
  linarith
