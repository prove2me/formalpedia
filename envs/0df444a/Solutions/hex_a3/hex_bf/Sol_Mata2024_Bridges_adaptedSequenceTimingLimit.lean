-- Prove2me | solution 1 for Mata2024.Bridges.adaptedSequenceTimingLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:12.376897+00:00
-- url     : https://prove2.me/submissions/65f6bbf8-81a4-49b9-81f2-384b9373cf88

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (A : ℕ→ℝ≥0→Ω→ℝ) (u : ℕ→ℝ≥0→ℝ≥0)
    (hA : ∀ n t, Measurable[F (u n t)] (A n t))
    (hu : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 t)) :
    Adapted F (fun t ω => limUnder atTop (fun n => A n t ω)) := by
  intro t
  let B (ω : Ω) := limUnder atTop (fun n => A n t ω)
  have H (s : ℝ≥0) (hs : t < s) : Measurable[F s] B := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hu t).eventually_lt_const hs)
    have hm (n : ℕ) : Measurable[F s] (A (n+N) t) :=
      (hA _ _).mono (F.mono (hN _ (Nat.le_add_left _ _)).le) le_rfl
    have hB (ω : Ω) : B ω = limUnder atTop (fun n => A (n+N) t ω) := by
      unfold B limUnder
      congr 1
      calc
        map (fun k => A k t ω) atTop =
            map (fun k => A k t ω) (map (fun n : ℕ => n+N) atTop) :=
          congrArg _ (map_add_atTop_eq_nat N).symm
        _ = _ := by rw [Filter.map_map]; rfl
    letI : MeasurableSpace Ω := F s
    have hh := (StronglyMeasurable.limUnder (l:=atTop) (fun n => (hm n).stronglyMeasurable)).measurable
    simpa only [← hB] using hh
  intro s hs
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  exact MeasurableSpace.measurableSet_iInf.mpr fun u =>
    MeasurableSpace.measurableSet_iInf.mpr fun hu => H u hu hs
