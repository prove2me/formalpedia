-- Prove2me | solution 1 for markedRawPathHistoryAndRestartLawV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:54:21.87477+00:00
-- url     : https://prove2.me/submissions/0fba6877-e2fe-4d88-801c-d480dab24b78

import Theorems.hex_b7.hex_d7.Thm_stoppedPathAndTimeHistoryObservableV9
import Theorems.hex_65.hex_67.Thm_markedChronologicalContactShiftedPathLawGivenStoppedEventV8
import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Ω ℝ (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (H : (NNReal → ℝ) → Nat → WithTop NNReal)
    (G : Nat → (NNReal → ℝ) → (NNReal → ℝ))
    (hHm : Measurable H) (hGm : ∀ n, Measurable (G n))
    (hH : ∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard}))
    (hG : ∀ᵐ w ∂P, ∀ n t, G n (fun t => X t w) t =
      X ((H (fun t => X t w) n).untopD 0+t) w-X ((H (fun t => X t w) n).untopD 0) w) :
    let path (w : Ω) := fun t => X t w
    let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
    ∃ hist : Nat → (NNReal → ℝ) → (NNReal × (NNReal → ℝ)),
      (∀ n, Measurable (hist n)) ∧
      (∀ᵐ w ∂P, ∀ n, hist n (path w) =
        ((H (path w) n).untopD 0, fun u => X (min u ((H (path w) n).untopD 0)) w)) ∧
      ∀ (n : Nat) (A : Set (NNReal × (NNReal → ℝ))), MeasurableSet A →
        Measure.map (G n ∘ path) (P.restrict (path ⁻¹' ((hist n) ⁻¹' A ∩ live n))) =
        P (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) • Measure.map path P := by
  dsimp only
  let path (w : Ω) := fun t => X t w
  let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
  let T (n : Nat) (w : Ω) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})
  have hp : Measurable path := measurable_pi_lambda _ hX.1
  have hstop : ∀ n, IsStopTime F (T n) :=
    (Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration P F X L hX hLocal hComplete hMarked).1
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let time (n : Nat) (x : NNReal → ℝ) := (H x n).untopD 0
  have htime (n : Nat) : Measurable (time n) :=
    (WithTop.measurable_untopD 0).comp ((measurable_pi_apply n).comp hHm)
  let hist (n : Nat) (x : NNReal → ℝ) := (time n x,fun u => E (x,min u (time n x)))
  have hhist (n : Nat) : Measurable (hist n) := by
    apply (htime n).prodMk
    apply measurable_pi_lambda
    intro u
    exact hE.comp (measurable_id.prodMk (measurable_const.min (htime n)))
  have hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2] with w hw
    exact fun t => (hw t).1
  have hEq : ∀ᵐ w ∂P, ∀ n, hist n (path w) =
      (time n (path w),fun u => X (min u (time n (path w))) w) := by
    filter_upwards [hRight] with w hw
    intro n
    refine Prod.ext rfl ?_
    funext u
    exact hEval (path w) hw _
  refine ⟨hist,hhist,hEq,?_⟩
  intro n A hA
  let stopped (w : Ω) := ((T n w).untopD 0,fun u => X (min u ((T n w).untopD 0)) w)
  let B := stopped ⁻¹' A
  have hB : @MeasurableSet Ω (InformationAtStop F (T n)) B :=
    stoppedPathAndTimeHistoryObservableV9 P F X (T n) hLocal.1 hComplete hAdapted (hstop n) hRight hA
  have hLive : MeasurableSet (live n) :=
    (measurableSet_eq_fun ((measurable_pi_apply n).comp hHm) measurable_const).compl
  have hBA : MeasurableSet (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) := hp ((hhist n hA).inter hLive)
  ext C hC
  rw [Measure.map_apply ((hGm n).comp hp) hC,Measure.restrict_apply (((hGm n).comp hp) hC),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hp hC]
  have hLft : P ((G n ∘ path) ⁻¹' C ∩ path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) =
      P {w | T n w ≠ ⊤ ∧ w ∈ B ∧
        (fun u => X ((T n w).untopD 0+u) w-X ((T n w).untopD 0) w) ∈ C} := by
    apply measure_congr
    filter_upwards [hEq,hH,hG] with w he hh hg
    have hh' : H (path w) n = T n w := hh n
    have hg' : G n (path w) = (fun u => X ((T n w).untopD 0+u) w-X ((T n w).untopD 0) w) := by
      funext u
      rw [hg n u,hh']
    have he' : hist n (path w) = stopped w := by
      rw [he n]
      simp only [time,hh',stopped]
    apply propext
    change (G n (path w) ∈ C ∧ hist n (path w) ∈ A ∧ H (path w) n ≠ ⊤) ↔
      (T n w ≠ ⊤ ∧ stopped w ∈ A ∧ _)
    rw [hg',he',hh']
    tauto
  have hRgt : P (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) = P {w | T n w ≠ ⊤ ∧ w ∈ B} := by
    apply measure_congr
    filter_upwards [hEq,hH] with w he hh
    have hh' : H (path w) n = T n w := hh n
    have he' : hist n (path w) = stopped w := by
      rw [he n]
      simp only [time,hh',stopped]
    apply propext
    change (hist n (path w) ∈ A ∧ H (path w) n ≠ ⊤) ↔ (T n w ≠ ⊤ ∧ stopped w ∈ A)
    rw [he',hh']
    exact and_comm
  rw [hLft,hRgt]
  exact markedChronologicalContactShiftedPathLawGivenStoppedEventV8 P F X L hX hLocal
    hComplete hMarked n B hB C hC
