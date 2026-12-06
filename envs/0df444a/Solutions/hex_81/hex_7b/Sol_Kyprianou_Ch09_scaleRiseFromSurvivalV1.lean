-- Prove2me | solution 1 for Kyprianou.Ch09.scaleRiseFromSurvivalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:36:57.38386+00:00
-- url     : https://prove2.me/submissions/108ccff9-5ffe-4a71-a517-d320d51e5995

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Filter Set
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℝ → Set Ω) (W : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hA : Monotone A)
    (hm : ∀ x : ℝ, 0 ≤ x → NullMeasurableSet (A x) P)
    (hFull : ∀ᵐ ω ∂P, ∃ n : ℕ, ω ∈ A (n : ℝ))
    (hRuin : ∀ x : ℝ, 0 ≤ x → 0 < P (A x)ᶜ)
    (hLaw : ∀ x : ℝ, 0 ≤ x → (P (A x)).toReal = c * W x) :
    MonotoneOn W (Ici 0) ∧ ∀ x > 0, ∃ y, x < y ∧ W x < W y := by
  have hU : P (univ : Set Ω) = 1 := measure_univ
  have hfull : P (⋃ n : ℕ, A (n : ℝ)) = 1 := by
    rw [← hU]
    apply measure_congr
    filter_upwards [hFull] with ω hω
    exact propext ⟨fun _ => mem_univ ω, fun _ => Set.mem_iUnion.mpr hω⟩
  have hLt (x : ℝ) (hx : 0 ≤ x) : P (A x) < 1 := by
    refine lt_of_le_of_ne (by rw [← hU]; exact measure_mono (subset_univ _)) ?_
    intro he
    have h := hRuin x hx
    rw [measure_compl₀ (hm x hx) (measure_ne_top P _), hU, he, tsub_self] at h
    exact (lt_irrefl _ h)
  have hmP : Monotone (fun n : ℕ => A (n : ℝ)) :=
    fun _ _ h => hA (Nat.cast_le.mpr h)
  have hi : ⨆ n : ℕ, P (A (n : ℝ)) = 1 := by
    rw [← hmP.measure_iUnion]
    exact hfull
  refine ⟨?_,?_⟩
  · intro x hx y hy hxy
    have h := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (hA hxy))
    rw [hLaw x hx, hLaw y hy] at h
    exact le_of_mul_le_mul_left h hc
  · intro x hx
    have hex : ∃ n : ℕ, P (A x) < P (A (n : ℝ)) := by
      by_contra hno
      have ha : (⨆ n : ℕ, P (A (n : ℝ))) ≤ P (A x) :=
        iSup_le (fun n => le_of_not_gt (fun hn => hno ⟨n,hn⟩))
      rw [hi] at ha
      exact (not_le_of_gt (hLt x hx.le)) ha
    obtain ⟨n,hn⟩ := hex
    refine ⟨(n : ℝ), ?_,?_⟩
    · exact lt_of_not_ge (fun hle => (not_le_of_gt hn) (measure_mono (hA hle)))
    · have h := (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top P _)).mpr hn
      rw [hLaw x hx.le, hLaw (n : ℝ) (Nat.cast_nonneg n)] at h
      exact lt_of_mul_lt_mul_left h hc.le
