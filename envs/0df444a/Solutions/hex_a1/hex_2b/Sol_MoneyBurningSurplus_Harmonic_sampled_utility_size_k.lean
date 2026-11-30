-- Prove2me | solution 1 for MoneyBurningSurplus.Harmonic.sampled_utility_size_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:15.357046+00:00
-- url     : https://prove2.me/submissions/8039bef4-078b-4088-baee-53345c30fb87

import Mathlib
import Theorems.hex_ac.hex_9d.Thm_MoneyBurningSurplus_Harmonic_avg_sum_erase_welfare
import Theorems.hex_a2.hex_9d.Thm_MoneyBurningSurplus_Harmonic_vcg_utility_eq

open MoneyBurningSurplus.Harmonic Finset

theorem solution
    {n : ℕ} (hn : 2 ≤ n) {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (tb : Finset O → O) (htb : IsTieBreak tb)
    (v : Fin n → O → ℝ) (hv : AGT.IsValProfile valuationDomain v)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sampledUtility tb v k = (k : ℝ) * (avgWelfare v k - avgWelfare v (k - 1)) := by
  have h1 : ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ i ∈ R, (v i (vcgOutcome tb R v) - hasmPay tb R i v)) =
        (k : ℝ) * welfare v R - ∑ i ∈ R, welfare v (R.erase i) := by
    intro R hR
    rw [Finset.sum_congr rfl (fun i hi => vcg_utility_eq hn tb htb v hv R i hi), Finset.sum_sub_distrib,
      Finset.sum_const, (Finset.mem_powersetCard.1 hR).2, nsmul_eq_mul]
  have h2 := avg_sum_erase_welfare hn v hv k hk1 hkn
  unfold sampledUtility
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, h2]
  unfold avgWelfare
  ring

