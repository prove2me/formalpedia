-- Prove2me | solution 1 for Kyprianou.Ch05.countableClockFiniteApproximationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:52:43.103464+00:00
-- url     : https://prove2.me/submissions/39791821-4cce-4b83-8c95-606c6e3e7e31

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A family with almost surely zero infimum admits finite-prefix
approximations hitting before a given positive horizon with high probability. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → ℝ≥0∞) (hT : ∀ n, Measurable (T n))
    (hz : ∀ᵐ w ∂P, (⨅ n, T n w) = 0)
    (δ ε : ℝ≥0∞) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k : ℕ, P {w | ∀ n ≤ k, δ ≤ T n w} < ε := by
  let A : ℕ → Set Ω := fun n => {w | T n w < δ}
  have hA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt (hT n) measurable_const
  have hU : P (⋃ n, A n) = 1 := by
    have he : ∀ᵐ w ∂P, w ∈ ⋃ n, A n := by
      filter_upwards [hz] with w hw
      have h : (⨅ n, T n w) < δ := hw.symm ▸ hδ
      obtain ⟨n, hn⟩ := iInf_lt_iff.mp h
      exact mem_iUnion.mpr ⟨n, hn⟩
    calc
      P (⋃ n, A n) = P univ := by
        apply measure_congr
        filter_upwards [he] with w hw
        exact propext ⟨fun _ => mem_univ w, fun _ => hw⟩
      _ = 1 := measure_univ
  rw [measure_iUnion_eq_iSup_accumulate] at hU
  have hlt : 1 - ε < (1 : ℝ≥0∞) := by
    exact ENNReal.sub_lt_self (by simp) (by simp) (ne_of_gt hε)
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp (hU.symm ▸ hlt)
  have hm : MeasurableSet (accumulate A k) :=
    MeasurableSet.iUnion (fun n => MeasurableSet.iUnion fun _ : n ≤ k => hA n)
  have he : {w | ∀ n ≤ k, δ ≤ T n w} = (accumulate A k)ᶜ := by
    ext w
    simp [accumulate, A, not_lt]
  refine ⟨k, ?_⟩
  rw [he, measure_compl hm (measure_ne_top _ _), measure_univ]
  rw [hU] at hk
  exact ENNReal.sub_lt_of_sub_lt (by simpa only [measure_univ] using measure_mono (subset_univ (accumulate A k)) (μ := P)) (Or.inl ENNReal.one_ne_top) hk
