-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.robustValue_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:07:40.299987+00:00
-- url     : https://prove2.me/submissions/1225aec2-99dc-410c-a835-3018ac5fbc75

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_c9.hex_8b.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_row_max

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} (M : Robust.Model 2 m N)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (t : ℕ) (h : t < N) (i : Fin 2) :
    Robust.robustValue M t i =
      ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a +
        (pn ⟨t, h⟩ i a * Robust.robustValue M (t + 1) 0 +
          (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M (t + 1) 1 +
          δ ⟨t, h⟩ i a * |Robust.robustValue M (t + 1) 0 - Robust.robustValue M (t + 1) 1|)) := by
  rw [Robust.robustValue, dif_pos h]
  refine iInf_congr fun a => ?_
  unfold Robust.actionValue
  congr 1
  have H := (RobustDP.interval_row_max (pn ⟨t, h⟩ i a) (δ ⟨t, h⟩ i a) (hδ0 _ _ _) (hδ1 _ _ _)
    (hδ2 _ _ _) (Robust.robustValue M (t + 1))).2.2.2
  rw [hrows]
  exact H.csSup_eq
