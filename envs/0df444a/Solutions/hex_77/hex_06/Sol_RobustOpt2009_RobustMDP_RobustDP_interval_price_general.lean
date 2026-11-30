-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_price_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:03.748201+00:00
-- url     : https://prove2.me/submissions/6aa8dbb8-1f2a-4566-82fc-39f77df4f4fc

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_b9.hex_e1.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation_span
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn lo hi : Fin N → Fin n → Fin m → Fin n → ℝ)
    (hq : ∀ t i a j, lo t i a j ≤ qn t i a j ∧ qn t i a j ≤ hi t i a j)
    (hq1 : ∀ t i a, ∑ j, qn t i a j = 1)
    (hrows : ∀ t i a, M.rows t i a =
      {p | (∀ j, lo t i a j ≤ p j ∧ p j ≤ hi t i a j) ∧ ∑ j, p j = 1})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (W S : ℝ) (hW : ∀ t i a, ∑ j, (hi t i a j - lo t i a j) ≤ W)
    (hS : ∀ s j k, |Robust.robustValue M0 s j - Robust.robustValue M0 s k| ≤ S) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (W * S / 2) := by
  have hsub : ∀ t i a, M0.rows t i a ⊆ M.rows t i a := by
    intro t i a x hx
    rw [hrows0] at hx; rw [Set.mem_singleton_iff] at hx; subst hx
    rw [hrows]; exact ⟨hq t i a, hq1 t i a⟩
  have low := (RobustDP.value_mono_rows M0 M hD hsub).1
  have hclose : ∀ t i a, ∀ x ∈ M.rows t i a, ∃ p ∈ M0.rows t i a, ∑ j, |x j - p j| ≤ W := by
    intro t i a x hx
    rw [hrows] at hx
    refine ⟨qn t i a, by rw [hrows0]; rfl, (Finset.sum_le_sum fun j _ => ?_).trans (hW t i a)⟩
    have h1 := hx.1 j; have h2 := hq t i a j
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have up := (RobustDP.rows_perturbation_span M0 M hD W S hclose).1 hS
  intro t i
  exact ⟨low t i, up t i⟩
