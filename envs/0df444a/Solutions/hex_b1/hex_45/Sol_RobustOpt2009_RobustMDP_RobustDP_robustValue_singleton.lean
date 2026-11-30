-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.robustValue_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:15:34.100294+00:00
-- url     : https://prove2.me/submissions/92f040dc-2402-497f-9af0-3871683171eb

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} (M : Robust.Model n m N)
    (P : Robust.Transition n m N) (hrows : ∀ t i a, M.rows t i a = {P t i a}) :
    (∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.robustValue M t i =
        ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + ∑ j, P ⟨t, h⟩ i a j * Robust.robustValue M (t + 1) j)) ∧
    (∀ t : ℕ, N ≤ t → Robust.robustValue M t = M.terminal) := by
  constructor
  · intro t h i
    rw [Robust.robustValue, dif_pos h]
    refine iInf_congr fun a => ?_
    unfold Robust.actionValue
    rw [hrows, Set.image_singleton, csSup_singleton]
  · intro t ht
    rw [Robust.robustValue, dif_neg (by omega)]
