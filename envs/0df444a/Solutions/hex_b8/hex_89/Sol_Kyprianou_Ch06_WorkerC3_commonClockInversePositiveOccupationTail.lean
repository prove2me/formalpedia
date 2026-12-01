-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.commonClockInversePositiveOccupationTail
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:00:37.609383+00:00
-- url     : https://prove2.me/submissions/1a7515b2-c846-40f3-9e71-ab5b1df1fa1a

import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
import Theorems.hex_84.hex_3a.Thm_Kyprianou_Ch06_WorkerC3_positiveContactImmediatelyAfterInverse
import Theorems.hex_bc.hex_a0.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAllContactWindows
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Stieltjes
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false



theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L A : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hF : IsFiltration F)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hA : IsContinuousLocalTimeAtMaximum P F X A)
    (hirr : IsIrregularFor P X 0 (Iio 0)) (r : NNReal) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
    let C (t : NNReal) (w : Omega) := L t w + A t w
    ∃ T : Omega → WithTop NNReal,
      IsStopTime G T ∧
      (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
      ∀ᵐ w ∂P, ∀ a : NNReal, T w < (a : WithTop NNReal) →
        0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
          (MaximumContactTimes X w ∩ Ioo ((T w).untopD 0) a) := by
  intro G C
  obtain ⟨T, hT1, hT2, -⟩ :=
    Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness
      P F X L A hX hF hL hA r
  refine ⟨T, hT1, hT2, ?_⟩
  filter_upwards [hT2, hX.2.2.2.2, hL.2.2.1, hA.2.2.1,
    Kyprianou.Ch06.WorkerC3.positiveOccupationAllContactWindows P X hX hirr]
    with w hTw hpath hLw hAw hocc
  intro a ha
  obtain ⟨hLc, hLm, hL0, fL, hfL, hsL⟩ := hLw
  obtain ⟨hAc, hAm, hA0, fA, hfA, hsA⟩ := hAw
  have hrc : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t := fun t => (hpath t).1
  have hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t) := by
    intro t
    have hbd := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun u => X u w)
      (fun t => hrc t) (fun t => by
        rcases (hpath t).2 with h0 | ⟨x, hx⟩
        · subst h0
          refine ⟨0, ?_⟩
          have : (nhdsWithin (0 : NNReal) (Set.Iio 0)) = ⊥ := by
            rw [show Set.Iio (0 : NNReal) = ∅ from Set.Iio_eq_empty_iff.mpr isMin_bot, nhdsWithin_empty]
          rw [this]; exact tendsto_bot
        · exact ⟨x, hx⟩) t
    obtain ⟨M, hM⟩ := hbd
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hM ⟨⟨u, hu⟩, rfl⟩
  have hCm : Monotone (fun t => C t w) := fun s t hst => add_le_add (hLm hst) (hAm hst)
  have hCc : Continuous (fun t => C t w) := hLc.add hAc
  have hC0 : C 0 w = 0 := by simp [C, hL0, hA0]
  have hCs : HasLocalTimeSupportAtMaximum X C w := by
    refine ⟨fL + fA, fun t => by simp [C, hfL t, hfA t], ?_⟩
    have e1 := hsL; have e2 := hsA
    simp only [hL0, hA0, hC0, NNReal.coe_zero, ENNReal.ofReal_zero, zero_smul, add_zero] at e1 e2 ⊢
    rw [StieltjesFunction.measure_add, Measure.support_add, e1, e2, Set.union_self]
  have hfin : inverseLocalTime C r w ≠ ⊤ := by
    rw [← hTw]; exact ne_top_of_lt ha
  have hlt : inverseLocalTime C r w < (a : WithTop NNReal) := by rw [← hTw]; exact ha
  obtain ⟨t, ht, htc⟩ := Kyprianou.Ch06.WorkerC3.positiveContactImmediatelyAfterInverse X C w
    hrc hb hCm hCc hC0 hCs r a hfin hlt
  rw [← hTw] at ht
  exact hocc _ _ ⟨t, ht, htc⟩
