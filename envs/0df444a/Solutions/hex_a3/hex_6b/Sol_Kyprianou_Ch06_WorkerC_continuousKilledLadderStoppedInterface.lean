-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousKilledLadderStoppedInterface
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:26:18.654892+00:00
-- url     : https://prove2.me/submissions/a1f5a148-a0cd-4777-8ca4-ca0fb52db6f1

import Theorems.hex_28.hex_c0.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderIncrementRegeneration
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_b7.hex_05.Thm_Kyprianou_Ch06_WorkerC_orderedLadderIncrementProduct
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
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

    let T : NNReal → Omega → WithTop NNReal := fun r w => inverseLocalTime L r w
    let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((T r w).untopD 0,(runningMaximum X ((T r w).untopD 0) w).toNNReal)
    let G : NNReal → MeasurableSpace Omega := fun r => InformationAtStop F (T r) ⊓ m
    let S : NNReal → Set Omega := fun r => {w | T r w ≠ ⊤}
    (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) →
    Monotone G ∧ (∀ t, G t ≤ m) ∧
    (∀ t, @Measurable Omega (NNReal × NNReal) (G t) inferInstance (Y t)) ∧
    (∀ t, @MeasurableSet Omega (G t) (S t)) ∧ Antitone S ∧
    (∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B)) := by
  classical
  dsimp only
  intro hc
  let T : NNReal → Omega → WithTop NNReal := fun r w => inverseLocalTime L r w
  let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
    ((T r w).untopD 0,(runningMaximum X ((T r w).untopD 0) w).toNNReal)
  let G : NNReal → MeasurableSpace Omega := fun r => InformationAtStop F (T r) ⊓ m
  let S : NNReal → Set Omega := fun r => {w | T r w ≠ ⊤}
  have hStop (r : NNReal) : IsStopTime F (T r) :=
    (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hLocal hComplete r).1
  have hNest (a b : NNReal) (hab : a ≤ b) :=
    Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes F (T a) (T b)
      hLocal.1.1 (hStop a) (hStop b) (fun w =>
        (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 hab)
  have hContact : ∀ᵐ w ∂P, ∀ r,
      X ((T r w).untopD 0) w = runningMaximum X ((T r w).untopD 0) w := by
    filter_upwards [hc,hLocal.2.2.2.1,hX.2.2.2.2] with w hcw hl hx
    intro r
    by_cases hr : T r w = ⊤
    · change X ((T r w).untopD 0) w = runningMaximum X ((T r w).untopD 0) w
      rw [hr,WithTop.untopD_top]
      simp [runningMaximum]
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hr
    have hR : T r w = (u : WithTop NNReal) := hu.symm
    have hb (v : NNReal) : BddAbove ((fun z : NNReal => X z w) '' Icc 0 v) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun z => X z w) (fun z => (hx z).1) (fun z => by
          rcases (hx z).2 with h | h
          · subst z
            exact ⟨X 0 w,by simp⟩
          · exact h) v
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlevel := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hl.2.1
      hcw.1 hcw.2 r u hR).1
    have he := Kyprianou.Ch06.WorkerC.continuousInverseContact X L w
      (fun z => (hx z).1) hb hl.2.1 hl.2.2 r u hR hlevel
    simpa only [hR,WithTop.untopD_coe] using he
  have hY (r : NNReal) : @Measurable Omega (NNReal × NNReal)
      (InformationAtStop F (T r)) inferInstance (Y r) := by
    have ht := (hNest r r le_rfl).2
    have hx := Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete P F hLocal.1 hComplete
      X hAdapted (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1)
      (T r) (hStop r)
    let Z : Omega → NNReal × NNReal := fun w =>
      ((T r w).untopD 0,(X ((T r w).untopD 0) w).toNNReal)
    have hz : @Measurable Omega (NNReal × NNReal)
        (InformationAtStop F (T r)) inferInstance Z :=
      ((WithTop.measurable_untopD 0).comp ht).prodMk (measurable_real_toNNReal.comp hx)
    let N : Set Omega := {w | Z w ≠ Y r w}
    have hn : P N = 0 := ae_iff.mp (show Z =ᵐ[P] Y r from by
      filter_upwards [hContact] with w hw
      simp [Z,Y,hw r])
    have hNull (A : Set Omega) (hA : P A = 0) :
        @MeasurableSet Omega (InformationAtStop F (T r)) A := by
      apply MeasurableSpace.measurableSet_generateFrom
      intro t
      exact hComplete t _ (measure_mono_null inter_subset_left hA)
    intro B hB
    let U := Y r ⁻¹' B
    let V := Z ⁻¹' B
    have he : U \ N = V \ N := by
      ext w
      by_cases hw : w ∈ N
      · simp [hw]
      · have hEq : Z w = Y r w := by simpa [N] using hw
        simp [U,V,hw,hEq]
    have hUN : P (U ∩ N) = 0 := measure_mono_null inter_subset_right hn
    have hu : U = (U \ N) ∪ (U ∩ N) := by ext w; simp
    change @MeasurableSet Omega (InformationAtStop F (T r)) U
    rw [hu,he]
    exact ((hz hB).diff (hNull N hn)).union (hNull _ hUN)

  have hTm (r : NNReal) : Measurable (T r) := by
    apply measurable_of_Iic
    intro u
    cases u using WithTop.recTopCoe with
    | top => simp
    | coe t => exact hLocal.1.2 t _ (hStop r t)
  have hYm (r : NNReal) : Measurable (Y r) := by
    letI : P.IsComplete := ⟨fun A hA => hLocal.1.2 0 A (hComplete 0 A hA)⟩
    have ht := (WithTop.measurable_untopD 0).comp (hTm r)
    have hx : Measurable (fun w => X ((T r w).untopD 0) w) := by
      apply (aemeasurable_iff_measurable (μ := P)).mp
      exact Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation P X hX.1
        (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1) _ ht
    apply (aemeasurable_iff_measurable (μ := P)).mp
    apply (ht.prodMk (measurable_real_toNNReal.comp hx)).aemeasurable.congr
    filter_upwards [hContact] with w hw
    simp [Y,hw r]
  refine ⟨fun a b hab => inf_le_inf_right m (hNest a b hab).1, fun _ => inf_le_right,?_,?_,?_,?_⟩
  · intro r B hB
    exact ⟨hY r hB,hYm r hB⟩
  · intro r
    have ht := (hNest r r le_rfl).2
    exact ⟨(ht (measurableSet_singleton ⊤)).compl,((hTm r) (measurableSet_singleton ⊤)).compl⟩
  · intro a b hab w hw
    exact fun h => hw (top_unique (h ▸ (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 hab))
  · intro s t D hD B hB
    have h := Kyprianou.Ch06.WorkerC.continuousKilledLadderIncrementRegeneration P F X L
      hX hLocal hComplete hc s t D hD.1 B hB
    simpa only [S,T,Y,Set.inter_def,Set.mem_setOf_eq,Set.mem_preimage, and_assoc, and_left_comm, and_comm] using h
