-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.greedy_worstRows_saddle_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:48:28.234718+00:00
-- url     : https://prove2.me/submissions/f17170dc-77bc-4b57-b705-baf242a72b15

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value
import Theorems.hex_ef.hex_f8.Thm_RobustOpt2009_RobustMDP_RobustDP_worstRows_isLeast

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (uS : Robust.Control n m N) (huS : Robust.Greedy M uS)
    (PS : Robust.Nature M) (hPS : Robust.WorstRows M PS)
    (t : ℕ) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    Robust.costFrom M.toData uS PS.val t q = ∑ i, q i * Robust.robustValue M t i ∧
    (∀ P : Robust.Nature M,
      Robust.costFrom M.toData uS P.val t q ≤ Robust.costFrom M.toData uS PS.val t q) ∧
    (∀ u : Robust.Control n m N,
      Robust.costFrom M.toData uS PS.val t q ≤ Robust.costFrom M.toData u PS.val t q) := by
  have hPE := RobustDP.policy_evaluation M uS t q hq
  have hgv := (RobustDP.robust_value_vs_policy_value M).2.1 uS huS t
  rw [hgv] at hPE
  have hWR := RobustDP.worstRows_isLeast M PS hPS t q hq
  have hup : ∀ P : Robust.Nature M,
      Robust.costFrom M.toData uS P.val t q ≤ ∑ i, q i * Robust.robustValue M t i :=
    fun P => hPE.2 ⟨P, rfl⟩
  have hlo : ∀ u : Robust.Control n m N,
      ∑ i, q i * Robust.robustValue M t i ≤ Robust.costFrom M.toData u PS.val t q :=
    fun u => hWR.2 ⟨u, rfl⟩
  have heq : Robust.costFrom M.toData uS PS.val t q = ∑ i, q i * Robust.robustValue M t i :=
    le_antisymm (hup PS) (hlo uS)
  refine ⟨heq, fun P => heq ▸ hup P, fun u => heq ▸ hlo u⟩
