-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_level_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:50:48.943168+00:00
-- url     : https://prove2.me/submissions/1bae2d24-af6a-40bb-bab7-d8cdd51df023

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows
import Theorems.hex_b6.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_kl_models_zero_radius
import Theorems.hex_b1.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_singleton

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (q : Robust.Transition n m N)
    (hq : ∀ t i a, q t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < q t i a j)
    (ρ ρ' : Fin N → Fin n → Fin m → ℝ) (hρ : ∀ t i a, ρ t i a ≤ ρ' t i a)
    (hM : ∀ t i a, M.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, q t i a j * Real.log (q t i a j / p j) ≤ ρ t i a ∧ ∀ j, 0 < p j})
    (hM' : ∀ t i a, M'.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, q t i a j * Real.log (q t i a j / p j) ≤ ρ' t i a ∧ ∀ j, 0 < p j}) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    ((∀ t i a, ρ t i a = 0) → ∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.robustValue M t i =
        ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + ∑ j, q ⟨t, h⟩ i a j * Robust.robustValue M (t + 1) j)) := by
  constructor
  · have hsub : ∀ t i a, M.rows t i a ⊆ M'.rows t i a := by
      intro t i a p hp
      rw [hM] at hp; rw [hM']
      exact ⟨hp.1, le_trans hp.2.1 (hρ t i a), hp.2.2⟩
    exact (RobustDP.value_mono_rows M M' hD hsub).1
  · intro h0
    have hsing : ∀ t i a, M.rows t i a = {q t i a} := by
      intro t i a
      rw [hM, h0]
      exact (RobustDP.kl_models_zero_radius (q t i a) (hq t i a) (hqpos t i a)).1
    exact (RobustDP.robustValue_singleton M q hsing).1
