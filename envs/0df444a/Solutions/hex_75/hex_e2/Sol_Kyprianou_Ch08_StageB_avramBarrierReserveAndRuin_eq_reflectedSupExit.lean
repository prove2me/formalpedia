-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramBarrierReserveAndRuin_eq_reflectedSupExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:49:08.410645+00:00
-- url     : https://prove2.me/submissions/cc50575e-baff-443b-b906-cb2f20f3ddc0

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal

open Kyprianou.Ch08

/-- The Avram controlled surplus from reserve a-x is a minus the Chapter 8 drawdown
    started at x. Consequently their strict exit clocks coincide, including time zero. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ω : Ω) :
    (∀ t : ℝ≥0,
      AvramDividend.Classical.riskProcess A (a - x)
          (AvramDividend.Classical.barrierStrategy A (a - x) a) t ω =
        a - reflectAtSup A.X x t ω) ∧
    AvramDividend.Classical.ruinTime A (a - x)
        (AvramDividend.Classical.barrierStrategy A (a - x) a) ω =
      (reflectedSupExit A.X x a ω : ℝ≥0∞) := by
  have hreserve (t : ℝ≥0) :
      AvramDividend.Classical.riskProcess A (a - x)
          (AvramDividend.Classical.barrierStrategy A (a - x) a) t ω =
        a - reflectAtSup A.X x t ω := by
    by_cases ht : t = 0
    · subst t
      have hs : runningSup A.X 0 ω = 0 := by
        have he : {y : ℝ | ∃ u : ℝ≥0, u ≤ 0 ∧ y = A.X u ω} = {0} := by
          ext y
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hz : u = 0 := le_antisymm hu (show 0 ≤ u from zero_le)
            simp [hz, A.X_zero]
          · intro hy
            exact ⟨0, le_rfl, by simpa [A.X_zero] using hy⟩
        rw [runningSup, he]
        simp
      simp [AvramDividend.Classical.riskProcess, AvramDividend.Classical.barrierStrategy,
        reflectAtSup, A.X_zero, hs, max_eq_left hx]
    · have hs : (⨆ s : Icc (0 : ℝ≥0) t, A.X s ω) = runningSup A.X t ω := by
        change sSup (Set.range fun s : Icc (0 : ℝ≥0) t => A.X s ω) = _
        unfold runningSup
        congr 1
        ext y
        constructor
        · rintro ⟨⟨u, _hu0, hut⟩, rfl⟩
          exact ⟨u, hut, rfl⟩
        · rintro ⟨u, hut, rfl⟩
          exact ⟨⟨u, zero_le, hut⟩, rfl⟩
      rw [AvramDividend.Classical.riskProcess, AvramDividend.Classical.barrierStrategy,
        if_neg ht, hs, reflectAtSup]
      rcases le_total x (runningSup A.X t ω) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ a - x - a + runningSup A.X t ω)]
        ring
      · rw [max_eq_left h, max_eq_left (by linarith : a - x - a + runningSup A.X t ω ≤ 0)]
        ring
  refine ⟨hreserve, ?_⟩
  unfold AvramDividend.Classical.ruinTime reflectedSupExit tauPlus
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, _, rfl, ht⟩
    exact iInf_le_of_le t (iInf_le _ (by rw [hreserve]; linarith))
  · refine le_iInf fun t => le_iInf fun ht => ?_
    have hpos : 0 < t := by
      refine lt_of_le_of_ne (show 0 ≤ t from zero_le) (Ne.symm ?_)
      intro hz
      subst t
      have hz' : a - x < 0 := by
        simpa [AvramDividend.Classical.riskProcess, AvramDividend.Classical.barrierStrategy,
          A.X_zero] using ht
      linarith
    refine sInf_le ⟨t, hpos, rfl, ?_⟩
    rw [hreserve] at ht
    linarith


