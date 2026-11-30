-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_price_of_robustness_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:13:42.581993+00:00
-- url     : https://prove2.me/submissions/b805a47c-ffa5-4e30-a4f1-6542946e62b8

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_cf.hex_a0.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_bounds
import Theorems.hex_6c.hex_91.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_price_of_robustness

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} [Nonempty (Fin m)]
    (M M0 : Robust.Model 2 m N)
    (hD : M0.toData = M.toData) (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (hrows0 : ∀ t i a, M0.rows t i a = {p | |p 0 - pn t i a| ≤ 0 ∧ p 1 = 1 - p 0})
    (Δ : ℝ) (hΔ : ∀ t i a, δ t i a ≤ Δ)
    (α β αN βN : ℝ) (hαβ : α ≤ β) (hc : ∀ t i a, α ≤ M.cost t i a ∧ M.cost t i a ≤ β)
    (hT : ∀ i, αN ≤ M.terminal i ∧ M.terminal i ≤ βN) :
    ∀ (t : ℕ) (i : Fin 2),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i +
        ((N - t : ℕ) : ℝ) * (Δ * ((βN - αN) + (N : ℝ) * (β - α))) := by
  have hB := RobustDP.robustValue_bounds M α β αN βN hc hT
  apply RobustDP.interval_price_of_robustness M M0 hD pn δ hδ0 hδ1 hδ2 hrows hrows0 Δ _ hΔ
  intro s
  obtain ⟨l0, u0⟩ := hB s 0
  obtain ⟨l1, u1⟩ := hB s 1
  have hNs : ((N - s : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N s
  have hm : ((N - s : ℕ) : ℝ) * (β - α) ≤ (N : ℝ) * (β - α) :=
    mul_le_mul_of_nonneg_right hNs (by linarith)
  rw [abs_le]
  constructor <;> nlinarith
