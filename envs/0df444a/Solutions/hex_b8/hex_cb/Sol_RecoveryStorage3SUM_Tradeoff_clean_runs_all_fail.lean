-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.clean_runs_all_fail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:16.474668+00:00
-- url     : https://prove2.me/submissions/71612e69-7945-47a3-b9c8-328c0f18700b

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ℕ) (NoRec : Fin J → Set Ω) (hind : iIndepSet NoRec μ) (S : Finset (Fin J)) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hS : ∀ j ∈ S, μ.real (NoRec j) ≤ q) (k : ℕ)
    (hk : k ≤ S.card) :
    μ.real (⋂ j ∈ S, NoRec j) ≤ q ^ k := by
  have h := hind.meas_biInter S
  rw [measureReal_def, h, ENNReal.toReal_prod]
  calc ∏ j ∈ S, (μ (NoRec j)).toReal = ∏ j ∈ S, μ.real (NoRec j) := rfl
    _ ≤ ∏ _j ∈ S, q := Finset.prod_le_prod (fun j _ => measureReal_nonneg) (fun j hj => hS j hj)
    _ = q ^ S.card := by simp
    _ ≤ q ^ k := pow_le_pow_of_le_one hq0 hq1 hk
