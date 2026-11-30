-- Prove2me | solution 1 for Kyprianou.Ch06.finiteTotalLocalTimeAttainedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:08:52.202138+00:00
-- url     : https://prove2.me/submissions/6a81ac40-0d65-4f52-8a99-a4244b9d31e9

import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
import Theorems.hex_11.hex_ac.Thm_Kyprianou_Ch06_Bridges_finiteClockAttainmentFromRegenerationV2
import Theorems.hex_0e.hex_84.Thm_Kyprianou_Ch06_Bridges_firstClockIncreaseStoppingTimeV2
import Theorems.hex_1a.hex_d1.Thm_Kyprianou_Ch06_Bridges_lateInverseClockGeometryV2
import Theorems.hex_a1.hex_2d.Thm_Kyprianou_Ch06_Bridges_lateInverseClockContactV2
import Theorems.hex_ed.hex_24.Thm_Kyprianou_Ch06_Bridges_clockRightPlateauOffContactV2
import Theorems.hex_2c.hex_02.Thm_Kyprianou_Ch06_Bridges_continuousClockNoJumpAcrossLevelV2
import Theorems.hex_bd.hex_54.Thm_Kyprianou_Ch06_Bridges_markedClockCannotJumpOffContactV2
import Theorems.hex_18.hex_ae.Thm_Kyprianou_Ch06_Bridges_stoppedClockBoundInformationAtStopV2
import Theorems.hex_c1.hex_48.Thm_Kyprianou_Ch06_Bridges_stoppedRegenerationIncrementIdentityV2
import Theorems.hex_a8.hex_1e.Thm_Kyprianou_Ch06_Bridges_positiveAnchoredClockIncrementOrConstantV2
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_d1.hex_39.Thm_Kyprianou_Ch06_Bridges_randomTimeEvaluationAEMeasurableV2
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- A finite total local-time clock reaches its final level at a finite physical time. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∀ᵐ omega ∂P, totalLocalTimeV2 L omega ≠ ⊤ →
      ∃ T : NNReal, ∀ t : NNReal, L t omega ≤ L T omega := by
  classical
  rcases hLocal with ⟨hF,hR,hA,hGood,hNontriv,hReg,hRegular,hIrregular⟩
  letI : P.IsComplete := Measure.isComplete_iff.mpr (fun A h => hF.2 0 A (hComplete 0 A h))
  have hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w) := hGood.mono fun _ h => h.2.1
  rcases Bridges.positiveAnchoredClockIncrementOrConstantV2 P L hmono with hc | ⟨u,δ,hδ,hq⟩
  · filter_upwards [hc] with w hw
    exact fun _ => ⟨0,fun t => (hw t).le⟩
  let T (n : Nat) (w : Omega) := excursionInverseClockV2 L (L n w) w
  have hT (n : Nat) : IsStopTime F (T n) :=
    Bridges.firstClockIncreaseStoppingTimeV2 F L hF hR hA P hmono hComplete n
  have hgeom : ∀ᵐ w ∂P, ∀ n : Nat,
      ((n : NNReal) : WithTop NNReal) ≤ T n w ∧
      ((¬ ∃ t : NNReal, ∀ s, L s w ≤ L t w) → T n w ≠ ⊤) := by
    filter_upwards [hmono] with w hw
    exact fun n => Bridges.lateInverseClockGeometryV2 L w hw n
  have hNoJump : ∀ᵐ w ∂P, ∀ n t : NNReal, n ≤ t →
      X t w ≠ runningMaximum X t w →
      (∀ v, v < t → L v w ≤ L n w) → L t w ≤ L n w := by
    rcases Bridges.closedPositiveEntranceRegularOrIrregularV2 P X hX with hr | hi
    · filter_upwards [hRegular hr] with w hw
      intro n t hnt _ hb
      exact Bridges.continuousClockNoJumpAcrossLevelV2 L w n t hw.1 hnt hb
    · obtain ⟨_,_,marks,_,_,_,_,hcount⟩ := hIrregular hi
      filter_upwards [hcount] with w hw
      exact Bridges.markedClockCannotJumpOffContactV2 X L marks w hw
  have hContact : ∀ᵐ w ∂P, ∀ n : Nat, T n w ≠ ⊤ →
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w := by
    filter_upwards [hGood,hX.2.2.2.2,hNoJump] with w hw hx hj
    have hcad : ProbabilityTheory.IsCadlag (fun t : NNReal => X t w) := by
      intro t
      obtain ⟨hr,hl⟩ := hx t
      refine ⟨hr,?_⟩
      rcases hl with hz | ⟨y,hy⟩
      · subst t
        exact ⟨0,by simp⟩
      · exact ⟨y,hy⟩
    have hbound (t : NNReal) : BddAbove ((fun s => X s w) '' Set.Icc 0 t) := by
      simpa only [one_mul] using
        Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hcad 1 t
    intro n hfin
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    have he : excursionInverseClockV2 L (L n w) w = (r : WithTop NNReal) := hr.symm
    have h := Bridges.lateInverseClockContactV2 X L w n r hw.2.1 he
      (fun t => Bridges.clockRightPlateauOffContactV2 X L w t
        (fun v => (hx v).1) hbound hw.2.1 hw.2.2)
      (hj n)
    simpa only [← hr,WithTop.untopD_coe] using h
  have hLm (t : NNReal) : Measurable (L t) := (hA t).mono (hF.2 t) le_rfl
  have hTm (n : Nat) : AEMeasurable (T n) P :=
    Bridges.randomLevelInverseClockAEMeasurableV2 P L (L n) hLm (hLm n).aemeasurable hmono
  have hEval (n : Nat) (v : NNReal) :
      AEMeasurable (fun w => L ((T n w).untopD 0+v) w) P := by
    have htime : AEMeasurable (fun w => (T n w).untopD 0+v) P :=
      ((WithTop.measurable_untopD 0).comp_aemeasurable (hTm n)).add aemeasurable_const
    have hrc : ∀ᵐ w ∂P, ∀ t,
        ContinuousWithinAt (fun s => (L s w : Real)) (Set.Ici t) t := by
      filter_upwards [hGood] with w hw
      exact fun t => NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hw.1 t)
    have hreal := Bridges.randomTimeEvaluationAEMeasurableV2 P
      (fun t w => (L t w : Real))
      (fun t => NNReal.continuous_coe.measurable.comp (hLm t)) hrc _ htime
    have he := continuous_real_toNNReal.measurable.comp_aemeasurable hreal
    apply he.congr
    filter_upwards [] with w
    exact Real.toNNReal_coe
  have hEval0 (n : Nat) : AEMeasurable (fun w => L ((T n w).untopD 0) w) P := by
    simpa only [add_zero] using hEval n 0
  apply Bridges.finiteClockAttainmentFromRegenerationV2 P L T
    (P {w | δ ≤ L u w - L 0 w}) (ne_of_gt hq) u δ hδ hmono
  · filter_upwards [hgeom] with w hw
    intro n hfin
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    simpa only [← hr,WithTop.untopD_coe,WithTop.coe_le_coe] using (hw n).1
  · filter_upwards [hgeom] with w hw
    exact fun hn n => (hw n).2 hn
  · intro K n
    have hdiff : AEMeasurable (fun w => L ((T n w).untopD 0+u) w - L ((T n w).untopD 0) w) P := (hEval n u).sub (hEval0 n)
    have hstep : NullMeasurableSet {w | δ ≤ L ((T n w).untopD 0+u) w - L ((T n w).untopD 0) w} P := nullMeasurableSet_le (α := NNReal) aemeasurable_const hdiff
    exact (nullMeasurableSet_eq_fun (hTm n) aemeasurable_const).compl.inter
      ((nullMeasurableSet_le (hEval0 n) (aemeasurable_const : AEMeasurable (fun _ : Omega => (K : NNReal)) P)).inter
      hstep)
  · intro K n
    have hC : P {w | T n w ≠ ⊤ ∧
        X ((T n w).untopD 0) w ≠ runningMaximum X ((T n w).untopD 0) w} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hContact)
      intro w hw hn
      exact hw.2 (hn n hw.1)
    let A := {w | L ((T n w).untopD 0) w ≤ (K : NNReal)}
    have hA' := Bridges.stoppedClockBoundInformationAtStopV2 P F L (T n)
      hF (hT n) hA hComplete (hGood.mono fun _ h => ⟨h.2.1,h.1⟩) K
    have h := Bridges.stoppedRegenerationIncrementIdentityV2 P F X L (T n)
      hReg (hT n) hC A hA' u δ
    simpa only [A,Set.mem_setOf_eq,mul_comm] using h
