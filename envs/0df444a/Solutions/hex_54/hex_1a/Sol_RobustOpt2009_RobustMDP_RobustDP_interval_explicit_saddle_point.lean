-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_explicit_saddle_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:06:33.620279+00:00
-- url     : https://prove2.me/submissions/5d77b324-9510-41ff-854c-01f513f7dd58

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_e8.hex_1f.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_worstRows_explicit
import Theorems.hex_64.hex_90.Thm_RobustOpt2009_RobustMDP_RobustDP_greedy_worstRows_saddle_point

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model 2 m N)
    (uS : Robust.Control 2 m N) (huS : Robust.Greedy M uS)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0}) :
    let P : Robust.Transition 2 m N := fun t i a =>
      if Robust.robustValue M (t.val + 1) 1 ≤ Robust.robustValue M (t.val + 1) 0 then
        ![pn t i a + δ t i a, 1 - (pn t i a + δ t i a)]
      else ![pn t i a - δ t i a, 1 - (pn t i a - δ t i a)]
    (∀ t i a, P t i a ∈ M.rows t i a) ∧
      ∀ (t : ℕ) (q : Fin 2 → ℝ), (∀ i, 0 ≤ q i) →
        Robust.costFrom M.toData uS P t q = ∑ i, q i * Robust.robustValue M t i ∧
        (∀ P' : Robust.Nature M,
          Robust.costFrom M.toData uS P'.val t q ≤ Robust.costFrom M.toData uS P t q) ∧
        (∀ u : Robust.Control 2 m N,
          Robust.costFrom M.toData uS P t q ≤ Robust.costFrom M.toData u P t q) := by
  intro P
  obtain ⟨hP, hW⟩ := RobustDP.interval_worstRows_explicit M pn δ hδ0 hδ1 hδ2 hrows
  refine ⟨hP, fun t q hq => ?_⟩
  exact RobustDP.greedy_worstRows_saddle_point M uS huS ⟨P, hP⟩ hW t q hq
