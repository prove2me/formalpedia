-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.rawTripleRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:04:06.755892+00:00
-- url     : https://prove2.me/submissions/034b7eb9-6985-4e34-89e6-559b9bf9df16

import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open ProbabilityTheory Set
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (L : NNReal → Omega → NNReal)
    (G : (NNReal → Real) → (NNReal → Real × Real × NNReal))
    (hG : Measurable G)
    (hOriginal : ∀ᵐ w ∂P, OriginalLocalTimeTriple X L w = G (fun u => X u w))
    (hShift : ∀ T : Omega → WithTop NNReal, IsStopTime F T →
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 →
      ∀ᵐ w ∂P, T w ≠ ⊤ →
        ShiftedLocalTimeTriple X L T w =
          G (fun u => X ((T w).untopD 0 + u) w - X ((T w).untopD 0) w)) :
    LocalTimeRegeneration P F X L := by
  classical
  let H : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
    ⟨F, hF.1.1, hF.1.2⟩
  letI : P.IsComplete := ⟨fun A hA => hF.1.2 0 A (hComplete 0 A hA)⟩
  intro T hT hContact A hA B hB
  let S : Set Omega := {w | T w ≠ ⊤}
  let Y : Omega → NNReal → Real := fun w u =>
    X ((T w).untopD 0 + u) w - X ((T w).untopD 0) w
  have hTm : Measurable T := by
    apply measurable_of_Iic
    intro t
    cases t using WithTop.recTopCoe with
    | top => simp
    | coe t => exact H.le t _ (hT t)
  have hSm : MeasurableSet S := (measurableSet_eq_fun hTm measurable_const).compl
  have hfin (w : Omega) (hw : T w ≠ ⊤) :
      T w = (((T w).untopD 0 : NNReal) : WithTop NNReal) := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [← hr, WithTop.untopD_coe]
  obtain ⟨hY,hLaw⟩ := Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw
    P H X hX hIndependentOfPast T hT (fun w => (T w).untopD 0) hfin
  have hAt := (Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation F T hT A).mp hA
  have hY' : AEMeasurable Y (P.restrict (A ∩ S)) :=
    hY.mono_measure (Measure.restrict_mono (s := A ∩ S) inter_subset_right le_rfl)
  have hYm : Measurable Y := by
    have hR : Measurable (fun w => (T w).untopD 0) :=
      (WithTop.measurable_untopD 0).comp hTm
    have hev (g : Omega → NNReal) (hg : Measurable g) :
        Measurable (fun w => X (g w) w) := by
      apply (aemeasurable_iff_measurable (μ := P)).mp
      exact Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
        P X hX.1 (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1) g hg
    exact measurable_pi_lambda _ (fun u => (hev _ (hR.add measurable_const)).sub (hev _ hR))
  have h := congrArg (fun M : Measure (NNReal → Real) => M (G ⁻¹' B)) (hLaw A hAt)
  rw [Measure.map_apply_of_aemeasurable hY' (hG hB), Measure.smul_apply,
    Measure.map_apply (measurable_pi_lambda _ hX.1) (hG hB),
    Measure.restrict_apply (hYm (hG hB))] at h
  have hl : {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B} =ᵐ[P]
      (Y ⁻¹' (G ⁻¹' B) ∩ (A ∩ S) : Set Omega) := by
    filter_upwards [hShift T hT hContact] with w hw
    change (T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B) =
      (G (Y w) ∈ B ∧ (w ∈ A ∧ T w ≠ ⊤))
    by_cases hs : T w = ⊤
    · simp [hs]
    · rw [hw hs]
      change (_ ∧ _ ∧ G (Y w) ∈ B) = _
      simp only [hs, ne_eq, not_false_eq_true, true_and, and_true]
      exact propext and_comm
  have hr : {w | OriginalLocalTimeTriple X L w ∈ B} =ᵐ[P]
      ((fun w u => X u w) ⁻¹' (G ⁻¹' B) : Set Omega) := by
    filter_upwards [hOriginal] with w hw
    change (OriginalLocalTimeTriple X L w ∈ B) = (G (fun u => X u w) ∈ B)
    rw [hw]
  have he : {w | T w ≠ ⊤ ∧ w ∈ A} = A ∩ S := by
    ext w
    simp [S, and_comm]
  rw [measure_congr hl,measure_congr hr,he]
  exact h
