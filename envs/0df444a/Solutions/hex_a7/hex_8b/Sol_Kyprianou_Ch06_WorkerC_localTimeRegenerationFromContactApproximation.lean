-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.localTimeRegenerationFromContactApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:31:05.485223+00:00
-- url     : https://prove2.me/submissions/57cca318-9141-4747-9c5b-12caa06acbc4

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_c6.hex_24.Thm_Kyprianou_Ch06_WorkerC_restrictedPathLawLimitUnderContactApproximation
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Regeneration at genuine contact stops passes to a limiting contact
observation, without requiring the limiting time to be a raw stopping time.
Measurable path versions suffice, so ambient completeness is unnecessary. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (R : Nat → Omega → WithTop NNReal)
    (hR : ∀ n, IsStopTime F (R n))
    (hContact : ∀ n, P {w | R n w ≠ ⊤ ∧ X ((R n w).untopD 0) w ≠
      runningMaximum X ((R n w).untopD 0) w} = 0)
    (D : Nat → Set Omega) (A : Set Omega)
    (hD : ∀ n, MeasurableSet (D n))
    (hDstop : ∀ n, @MeasurableSet Omega (InformationAtStop F (R n)) (D n))
    (hDfin : ∀ n w, w ∈ D n → R n w ≠ ⊤)
    (hA : MeasurableSet A)
    (T : Omega → WithTop NNReal)
    (Y : Nat → Omega → NNReal → Real × Real × NNReal)
    (V Z : Omega → NNReal → Real × Real × NNReal)
    (hY : ∀ n u, Measurable (fun w => Y n w u))
    (hV : ∀ u, Measurable (fun w => V w u))
    (hZ : ∀ u, Measurable (fun w => Z w u))
    (hYE : ∀ n, ∀ᵐ w ∂P, w ∈ D n → Y n w = ShiftedLocalTimeTriple X L (R n) w)
    (hVE : ∀ᵐ w ∂P, w ∈ A → V w = ShiftedLocalTimeTriple X L T w)
    (hZE : ∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w)
    (hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A)
    (hLimit : ∀ᵐ w ∂P, w ∈ A → ∀ u,
      Tendsto (fun n => Y n w u) atTop (nhds (V w u))) :
    ∀ B : Set (NNReal → Real × Real × NNReal), MeasurableSet B →
      P {w | w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B} =
        P A * P {w | OriginalLocalTimeTriple X L w ∈ B} := by
  classical
  have hZm : Measurable Z := measurable_pi_lambda _ hZ
  have hVm : Measurable V := measurable_pi_lambda _ hV
  have hYm (n : Nat) : Measurable (Y n) := measurable_pi_lambda _ (hY n)
  have hLaw (n : Nat) : (P.restrict (D n)).map (Y n) = P (D n) • P.map Z := by
    ext B hB
    rw [Measure.map_apply (hYm n) hB,Measure.restrict_apply (hYm n hB),
      Measure.smul_apply,Measure.map_apply hZm hB,smul_eq_mul]
    have hl : (Y n ⁻¹' B ∩ D n : Set Omega) =ᵐ[P]
        {w | R n w ≠ ⊤ ∧ w ∈ D n ∧ ShiftedLocalTimeTriple X L (R n) w ∈ B} := by
      filter_upwards [hYE n] with w hw
      change (Y n w ∈ B ∧ w ∈ D n) =
        (R n w ≠ ⊤ ∧ w ∈ D n ∧ ShiftedLocalTimeTriple X L (R n) w ∈ B)
      by_cases hd : w ∈ D n
      · simp [hd,hDfin n w hd,hw hd]
      · simp [hd]
    have hr : Z ⁻¹' B =ᵐ[P] {w | OriginalLocalTimeTriple X L w ∈ B} := by
      filter_upwards [hZE] with w hw
      change (Z w ∈ B) = (OriginalLocalTimeTriple X L w ∈ B)
      rw [hw]
    have hd : {w | R n w ≠ ⊤ ∧ w ∈ D n} = D n := by
      ext w
      exact ⟨fun h => h.2,fun h => ⟨hDfin n w h,h⟩⟩
    rw [measure_congr hl,measure_congr hr]
    simpa only [hd] using hReg (R n) (hR n) (hContact n) (D n) (hDstop n) B hB
  have h := Kyprianou.Ch06.WorkerC.restrictedPathLawLimitUnderContactApproximation
    P Y V Z hY hV hZ D A hD hA hEvents hLimit hLaw
  intro B hB
  have he := congrArg (fun M : Measure (NNReal → Real × Real × NNReal) => M B) h
  rw [Measure.map_apply hVm hB,Measure.restrict_apply (hVm hB),
    Measure.smul_apply,Measure.map_apply hZm hB,smul_eq_mul] at he
  have hl : (V ⁻¹' B ∩ A : Set Omega) =ᵐ[P] {w | w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B} := by
    filter_upwards [hVE] with w hw
    change (V w ∈ B ∧ w ∈ A) = (w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B)
    by_cases ha : w ∈ A
    · simp [ha,hw ha]
    · simp [ha]
  have hr : Z ⁻¹' B =ᵐ[P] {w | OriginalLocalTimeTriple X L w ∈ B} := by
    filter_upwards [hZE] with w hw
    change (Z w ∈ B) = (OriginalLocalTimeTriple X L w ∈ B)
    rw [hw]
  rwa [measure_congr hl,measure_congr hr] at he
