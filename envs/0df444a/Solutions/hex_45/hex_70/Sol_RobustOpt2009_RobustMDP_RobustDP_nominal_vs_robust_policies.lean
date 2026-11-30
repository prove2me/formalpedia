-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.nominal_vs_robust_policies
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:36:12.895436+00:00
-- url     : https://prove2.me/submissions/0152ae07-8c61-4a25-8a4a-a86be449e70c

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_c7.hex_b6.Thm_RobustOpt2009_RobustMDP_RobustDP_greedy_iff_optimal
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M0.toData = M.toData) (hrows : ∀ t i a, M0.rows t i a ⊆ M.rows t i a)
    (uR uN : Robust.Control n m N) (hR : Robust.Greedy M uR) (hN : Robust.Greedy M0 uN)
    (t : ℕ) (i : Fin n) :
    Robust.policyValue M uR t i ≤ Robust.policyValue M uN t i ∧
    Robust.policyValue M0 uN t i ≤ Robust.policyValue M0 uR t i ∧
    Robust.policyValue M0 uR t i ≤ Robust.policyValue M uR t i ∧
    Robust.policyValue M0 uN t i ≤ Robust.policyValue M uN t i := by
  have hRopt := (RobustDP.greedy_iff_optimal M uR).mp hR t
  have hNopt := (RobustDP.greedy_iff_optimal M0 uN).mp hN t
  have hmono := (RobustDP.value_mono_rows M0 M hD.symm hrows).2
  refine ⟨?_, ?_, hmono uR t i, hmono uN t i⟩
  · rw [hRopt]; exact (RobustDP.robust_value_vs_policy_value M).1 uN t i
  · rw [hNopt]; exact (RobustDP.robust_value_vs_policy_value M0).1 uR t i
