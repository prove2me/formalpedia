-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_price_of_robustness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:55:01.490416+00:00
-- url     : https://prove2.me/submissions/aeb8eb1e-a994-4bf1-ad96-29119b42b5a0

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_dc.hex_e2.Thm_RobustOpt2009_RobustMDP_RobustDP_finite_pinsker
import Theorems.hex_9c.hex_eb.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn : Fin N → Fin n → Fin m → Fin n → ℝ)
    (hqn : ∀ t i a, qn t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < qn t i a j)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hrows : ∀ t i a, M.rows t i a =
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, qn t i a j * Real.log (qn t i a j / p j) ≤ ρ})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (B : ℝ) (hB : ∀ s j, |Robust.robustValue M0 s j| ≤ B) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤
        Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (Real.sqrt (2 * ρ) * B) := by
  have hsub : ∀ t i a, M0.rows t i a ⊆ M.rows t i a := by
    intro t i a x hx
    rw [hrows0] at hx; rw [Set.mem_singleton_iff] at hx; subst hx
    rw [hrows]
    refine ⟨hqn t i a, hqpos t i a, ?_⟩
    have : ∀ j, qn t i a j * Real.log (qn t i a j / qn t i a j) = 0 := fun j => by
      rw [div_self (hqpos t i a j).ne', Real.log_one, mul_zero]
    simp only [this, Finset.sum_const_zero]; exact hρ
  have low := (RobustDP.value_mono_rows M0 M hD hsub).1
  have hclose : ∀ t i a, ∀ x ∈ M.rows t i a, ∃ p ∈ M0.rows t i a,
      ∑ j, |x j - p j| ≤ Real.sqrt (2 * ρ) := by
    intro t i a x hx
    rw [hrows] at hx
    refine ⟨qn t i a, by rw [hrows0]; rfl, ?_⟩
    have hp := RobustDP.finite_pinsker (qn t i a) x (hqn t i a) hx.1 hx.2.1
    have hsym : ∑ j, |x j - qn t i a j| = ∑ j, |qn t i a j - x j| :=
      Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
    have h2 : (∑ j, |x j - qn t i a j|) ^ 2 ≤ 2 * ρ := by rw [hsym]; linarith [hx.2.2]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h2)
  have up := (RobustDP.rows_perturbation M0 M hD _ B hclose).1 hB
  intro t i
  exact ⟨low t i, up t i⟩
