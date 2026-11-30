-- Prove2me | solution 1 for Kyprianou.Ch06.continuousInverseFiniteHorizonTailSubmultiplicative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:07:12.035396+00:00
-- url     : https://prove2.me/submissions/cc263c84-9060-44a6-8421-f5e8c25bcc2e

import Theorems.hex_3f.hex_b1.Thm_Kyprianou_Ch06_continuousKilledLadderIncrementRegenerationModifiedStop
import Theorems.hex_7e.hex_7b.Thm_Kyprianou_Ch06_rationalInverseStoppingTimeModification
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The finite-horizon inverse tail is submultiplicative in local-time level. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t r : NNReal) :
    P {w | inverseLocalTime L (s+t) w ≤ (r:WithTop NNReal)} ≤
      P {w | inverseLocalTime L s w ≤ (r:WithTop NNReal)} *
        P {w | inverseLocalTime L t w ≤ (r:WithTop NNReal)} := by
  obtain ⟨U,hU,hEq⟩ := rationalInverseStoppingTimeModification P F L
    hL.1 hL.2.1 hL.2.2.1 (hL.2.2.2.1.mono fun w hw => hw.1) s
  let D : Set Omega := {w | U w ≤ (r:WithTop NNReal)}
  have hD : @MeasurableSet Omega (InformationAtStop F U) D := by
    apply MeasurableSpace.measurableSet_generateFrom
    intro v
    have he : D ∩ {w | U w ≤ (v:WithTop NNReal)} =
        {w | U w ≤ ((min r v:NNReal):WithTop NNReal)} := by
      ext w
      simp [D]
      exact le_min_iff.symm
    rw [he]
    exact hL.1.1 (min_le_right r v) _ (hU (min r v))
  let B : Set (NNReal × NNReal) := {p | p.1 ≤ r}
  have hB : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  have hR := continuousKilledLadderIncrementRegenerationModifiedStop
    P F X L hX hL hCont s t U hU hEq D hD B hB
  let T (u : NNReal) (w : Omega) := inverseLocalTime L u w
  have hLeft : P {w | T (s+t) w ≤ (r:WithTop NNReal)} ≤
      P {w | T (s+t) w ≠ ⊤ ∧ w ∈ D ∧
        (T (s+t) w).untopD 0 - (T s w).untopD 0 ≤ r} := by
    apply measure_mono_ae
    filter_upwards [hEq] with w hw
    intro h
    change T (s+t) w ≤ (r:WithTop NNReal) at h
    have hfin : T (s+t) w ≠ ⊤ := ne_of_lt (h.trans_lt (WithTop.coe_lt_top r))
    have hm : T s w ≤ T (s+t) w :=
      (WorkerC.inverseClockSurvivalAndMonotonicity L w).1 le_self_add
    refine ⟨hfin,?_,?_⟩
    · change U w ≤ (r:WithTop NNReal)
      rw [hw]
      exact hm.trans h
    · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← ha,WithTop.untopD_coe]
      exact tsub_le_self.trans (WithTop.coe_le_coe.mp (ha ▸ h))
  have hDmeasure : P {w | T s w ≠ ⊤ ∧ w ∈ D} =
      P {w | T s w ≤ (r:WithTop NNReal)} := by
    apply measure_congr
    filter_upwards [hEq] with w hw
    apply propext
    change (T s w ≠ ⊤ ∧ U w ≤ (r:WithTop NNReal)) ↔ T s w ≤ (r:WithTop NNReal)
    rw [hw]
    exact ⟨fun h => h.2,fun h => ⟨ne_of_lt (h.trans_lt (WithTop.coe_lt_top r)),h⟩⟩
  have hTmeasure : P {w | T t w ≠ ⊤ ∧ (T t w).untopD 0 ≤ r} =
      P {w | T t w ≤ (r:WithTop NNReal)} := by
    congr 1
    ext w
    by_cases ht : T t w = ⊤
    · simp only [mem_setOf_eq,ht,ne_eq,not_true_eq_false,false_and]
      exact iff_false_intro (not_le_of_gt (WithTop.coe_lt_top r)) |>.symm
    · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ht
      change (T t w ≠ ⊤ ∧ (T t w).untopD 0 ≤ r) ↔ T t w ≤ (r:WithTop NNReal)
      rw [← ha,WithTop.untopD_coe,WithTop.coe_le_coe]
      exact ⟨fun h => h.2,fun h => ⟨WithTop.coe_ne_top,h⟩⟩
  change P {w | T (s+t) w ≠ ⊤ ∧ w ∈ D ∧
      (T (s+t) w).untopD 0 - (T s w).untopD 0 ≤ r} =
      P {w | T s w ≠ ⊤ ∧ w ∈ D} *
      P {w | T t w ≠ ⊤ ∧ (T t w).untopD 0 ≤ r} at hR
  rw [hDmeasure,hTmeasure] at hR
  exact hLeft.trans_eq hR
