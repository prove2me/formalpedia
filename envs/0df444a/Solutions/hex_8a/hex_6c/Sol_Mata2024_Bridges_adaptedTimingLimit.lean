-- Prove2me | solution 1 for Mata2024.Bridges.adaptedTimingLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:46:14.348199+00:00
-- url     : https://prove2.me/submissions/cfeea650-2a04-4633-b7b7-432082dbbcbc

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A)
    (u : ℕ→ℝ≥0→ℝ≥0) (hu : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 t)) :
    Adapted F (fun t ω => limUnder atTop (fun n => A (u n t) ω)) := by
  intro t
  let B (ω : Ω) := limUnder atTop (fun n => A (u n t) ω)
  have H (s : ℝ≥0) (hs : t < s) : Measurable[F s] B := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hu t).eventually_lt_const hs)
    have hm (n : ℕ) : Measurable[F s] (A (u (n+N) t)) :=
      (hA _).mono (F.mono (hN _ (Nat.le_add_left _ _)).le) le_rfl
    have hB (ω : Ω) : B ω = limUnder atTop (fun n => A (u (n+N) t) ω) := by
      unfold B limUnder
      congr 1
      calc
        map (fun k => A (u k t) ω) atTop =
            map (fun k => A (u k t) ω) (map (fun n : ℕ => n+N) atTop) :=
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
