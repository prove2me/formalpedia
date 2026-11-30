-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_price_of_robustness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:27.269152+00:00
-- url     : https://prove2.me/submissions/a56629b7-4542-4a8a-a1a8-938ad0d40c7e

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_4b.hex_fc.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_interval
import Theorems.hex_82.hex_50.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_value_mono_radius

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model 2 m N)
    (hD : M0.toData = M.toData) (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (hrows0 : ∀ t i a, M0.rows t i a = {p | |p 0 - pn t i a| ≤ 0 ∧ p 1 = 1 - p 0})
    (Δ K : ℝ) (hΔ : ∀ t i a, δ t i a ≤ Δ)
    (hK : ∀ s : ℕ, |Robust.robustValue M s 0 - Robust.robustValue M s 1| ≤ K) :
    ∀ (t : ℕ) (i : Fin 2),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (Δ * K) := by
  have hlow := (RobustDP.interval_value_mono_radius M0 M hD.symm pn (fun _ _ _ => 0) δ hδ0
    hrows0 hrows).1
  have hc : M0.cost = M.cost := by
    have := congrArg Robust.Data.cost hD; simpa using this
  have hT : M0.terminal = M.terminal := by
    have := congrArg Robust.Data.terminal hD; simpa using this
  have hK0 : ∀ s, 0 ≤ K := fun s => le_trans (abs_nonneg _) (hK s)
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin 2,
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (Δ * K) := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [Robust.robustValue, dif_neg (by omega), Robust.robustValue, dif_neg (by omega), hT,
        show N - t = 0 by omega]
      simp
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · rw [RobustDP.robustValue_interval M pn δ hδ0 hδ1 hδ2 hrows t h i,
          RobustDP.robustValue_interval M0 pn (fun _ _ _ => 0) (fun _ _ _ => le_refl 0)
            (fun t i a => le_trans (hδ0 t i a) (hδ1 t i a))
            (fun t i a => le_trans (hδ0 t i a) (hδ2 t i a)) hrows0 t h i]
        have hN : ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        set C := ((N - (t + 1) : ℕ) : ℝ) * (Δ * K) with hCdef
        have ih0 := ih (t + 1) (by omega) 0
        have ih1 := ih (t + 1) (by omega) 1
        have hA : ∀ a : Fin m,
            M.cost ⟨t, h⟩ i a + (pn ⟨t, h⟩ i a * Robust.robustValue M (t + 1) 0 +
              (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M (t + 1) 1 +
              δ ⟨t, h⟩ i a * |Robust.robustValue M (t + 1) 0 - Robust.robustValue M (t + 1) 1|) ≤
            (M0.cost ⟨t, h⟩ i a + (pn ⟨t, h⟩ i a * Robust.robustValue M0 (t + 1) 0 +
              (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M0 (t + 1) 1 +
              0 * |Robust.robustValue M0 (t + 1) 0 - Robust.robustValue M0 (t + 1) 1|)) +
              ((N - t : ℕ) : ℝ) * (Δ * K) := by
          intro a
          rw [hc, hN]
          have hp0 : 0 ≤ pn ⟨t, h⟩ i a := le_trans (hδ0 _ _ _) (hδ1 _ _ _)
          have hp1 : 0 ≤ 1 - pn ⟨t, h⟩ i a := le_trans (hδ0 _ _ _) (hδ2 _ _ _)
          have e1 := mul_le_mul_of_nonneg_left ih0 hp0
          have e2 := mul_le_mul_of_nonneg_left ih1 hp1
          have e3 : δ ⟨t, h⟩ i a * |Robust.robustValue M (t + 1) 0 - Robust.robustValue M (t + 1) 1|
              ≤ Δ * K :=
            mul_le_mul (hΔ _ _ _) (hK (t + 1)) (abs_nonneg _) (le_trans (hδ0 ⟨t, h⟩ i a) (hΔ ⟨t, h⟩ i a))
          nlinarith
        set B := ((N - t : ℕ) : ℝ) * (Δ * K)
        have : (⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + (pn ⟨t, h⟩ i a * Robust.robustValue M (t + 1) 0 +
              (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M (t + 1) 1 +
              δ ⟨t, h⟩ i a * |Robust.robustValue M (t + 1) 0 - Robust.robustValue M (t + 1) 1|))) - B ≤
            ⨅ a : Fin m, (M0.cost ⟨t, h⟩ i a + (pn ⟨t, h⟩ i a * Robust.robustValue M0 (t + 1) 0 +
              (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M0 (t + 1) 1 +
              0 * |Robust.robustValue M0 (t + 1) 0 - Robust.robustValue M0 (t + 1) 1|)) := by
          apply le_ciInf
          intro a
          have := ciInf_le (Set.finite_range fun a : Fin m =>
            M.cost ⟨t, h⟩ i a + (pn ⟨t, h⟩ i a * Robust.robustValue M (t + 1) 0 +
              (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M (t + 1) 1 +
              δ ⟨t, h⟩ i a * |Robust.robustValue M (t + 1) 0 - Robust.robustValue M (t + 1) 1|)).bddBelow a
          have := hA a
          linarith
        linarith
      · rw [Robust.robustValue, dif_neg h, Robust.robustValue, dif_neg h, hT,
          show N - t = 0 by omega]
        simp
  intro t i
  exact ⟨hlow t i, key N t (by omega) i⟩
