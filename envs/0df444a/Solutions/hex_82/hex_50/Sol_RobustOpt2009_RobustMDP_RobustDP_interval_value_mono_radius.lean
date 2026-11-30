-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_value_mono_radius
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:20:01.549002+00:00
-- url     : https://prove2.me/submissions/dad9c0b8-a5e6-4b18-a442-c9aaf183d0c6

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} (M M' : Robust.Model 2 m N)
    (hD : M'.toData = M.toData) (pn δ δ' : Fin N → Fin 2 → Fin m → ℝ)
    (hδδ' : ∀ t i a, δ t i a ≤ δ' t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (hrows' : ∀ t i a, M'.rows t i a = {p | |p 0 - pn t i a| ≤ δ' t i a ∧ p 1 = 1 - p 0}) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    (∀ (u : Robust.Control 2 m N) (t : ℕ), Robust.policyValue M u t ≤ Robust.policyValue M' u t) := by
  apply RobustDP.value_mono_rows M M' hD
  intro t i a p hp
  rw [hrows] at hp
  rw [hrows']
  exact ⟨le_trans hp.1 (hδδ' t i a), hp.2⟩
