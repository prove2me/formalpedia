-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.discovery_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:46:13.571137+00:00
-- url     : https://prove2.me/submissions/9c728d44-1a9f-46a1-9332-8cd98c376d39

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Fc : Finset ℤ) (K : ℕ) (NotIso : ℤ → Fin K → Set Ω)
    (hmeas : ∀ a k, MeasurableSet (NotIso a k)) (hind : ∀ a ∈ Fc, iIndepSet (NotIso a) μ)
    (hp : ∀ a ∈ Fc, ∀ k, μ.real (NotIso a k) ≤ 2 / 3) (n : ℝ) (hF : (Fc.card : ℝ) ≤ n) :
    μ.real (⋃ a ∈ Fc, ⋂ k, NotIso a k) ≤ n * (2 / 3) ^ K := by
  have hone : ∀ a ∈ Fc, μ.real (⋂ k, NotIso a k) ≤ (2 / 3) ^ K := by
    intro a ha
    have h := (iIndepSet_iff_meas_biInter (hmeas a)).mp (hind a ha) Finset.univ
    simp only [Finset.mem_univ, Set.iInter_true] at h
    rw [measureReal_def, h, ENNReal.toReal_prod]
    calc ∏ k, (μ (NotIso a k)).toReal = ∏ k, μ.real (NotIso a k) := rfl
      _ ≤ ∏ _k : Fin K, (2 / 3 : ℝ) :=
          Finset.prod_le_prod (fun k _ => measureReal_nonneg) (fun k _ => hp a ha k)
      _ = (2 / 3) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc μ.real (⋃ a ∈ Fc, ⋂ k, NotIso a k) ≤ ∑ a ∈ Fc, μ.real (⋂ k, NotIso a k) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ Fc, (2 / 3 : ℝ) ^ K := Finset.sum_le_sum hone
    _ = Fc.card * (2 / 3) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * (2 / 3) ^ K := mul_le_mul_of_nonneg_right hF (by positivity)
