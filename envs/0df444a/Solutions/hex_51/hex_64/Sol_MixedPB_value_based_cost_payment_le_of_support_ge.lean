-- Prove2me | solution 1 for MixedPB.value_based_cost_payment_le_of_support_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:00:04.823147+00:00
-- url     : https://prove2.me/submissions/40d8cc6c-bfa5-4ec4-bf9c-8ad3b560f53b

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (vstar : ℝ) (k : ℕ) (hk : 0 < k)
    (hsupp : ∀ q ∈ P₀, k ≤ (supporters I q).card) (i : Fin n) :
    valueBasedPayment I I.cost P₀ vstar i ≤ voterSatisfaction I I.cost i P₀ / k := by
  have hsat : voterSatisfaction I I.cost i P₀ = ∑ p ∈ P₀ ∩ I.approvals i, I.cost p := by
    unfold voterSatisfaction
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [hsat, Finset.sum_div]
  unfold valueBasedPayment
  refine Finset.sum_le_sum fun q hq => ?_
  have hq0 : q ∈ P₀ := (Finset.mem_inter.1 hq).1
  have hc := I.cost_pos q
  have hkq : (k : ℝ) ≤ (supporters I q).card := by exact_mod_cast hsupp q hq0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hval : projectValue I I.cost q = (supporters I q).card := by
    unfold projectValue; field_simp
  rw [hval]
  calc I.cost q / max ((supporters I q).card : ℝ) vstar ≤ I.cost q / (supporters I q).card :=
        div_le_div_of_nonneg_left hc.le (by linarith) (le_max_left _ _)
    _ ≤ I.cost q / k := div_le_div_of_nonneg_left hc.le hk0 hkq
