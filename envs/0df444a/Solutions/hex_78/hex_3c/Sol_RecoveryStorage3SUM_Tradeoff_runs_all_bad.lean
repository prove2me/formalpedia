-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.runs_all_bad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:48:33.516513+00:00
-- url     : https://prove2.me/submissions/c0e64cc4-d433-467d-8dbc-9593f23b970d

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ℕ) (Bad Uncl NoRec : Fin J → Set Ω) (hmeas : ∀ j, MeasurableSet (Bad j))
    (hind : iIndepSet Bad μ) (hsub : ∀ j, Bad j ⊆ Uncl j ∪ NoRec j) (q1 q2 : ℝ)
    (h1 : ∀ j, μ.real (Uncl j) ≤ q1) (h2 : ∀ j, μ.real (NoRec j) ≤ q2) :
    μ.real (⋂ j, Bad j) ≤ (q1 + q2) ^ J := by
  have hb : ∀ j, μ.real (Bad j) ≤ q1 + q2 := by
    intro j
    calc μ.real (Bad j) ≤ μ.real (Uncl j ∪ NoRec j) := measureReal_mono (hsub j) (measure_ne_top _ _)
      _ ≤ μ.real (Uncl j) + μ.real (NoRec j) := measureReal_union_le _ _
      _ ≤ q1 + q2 := add_le_add (h1 j) (h2 j)
  have h := (iIndepSet_iff_meas_biInter hmeas).mp hind Finset.univ
  simp only [Finset.mem_univ, Set.iInter_true] at h
  rw [measureReal_def, h, ENNReal.toReal_prod]
  calc ∏ j, (μ (Bad j)).toReal = ∏ j, μ.real (Bad j) := rfl
    _ ≤ ∏ _j : Fin J, (q1 + q2) :=
        Finset.prod_le_prod (fun j _ => measureReal_nonneg) (fun j _ => hb j)
    _ = (q1 + q2) ^ J := by simp
