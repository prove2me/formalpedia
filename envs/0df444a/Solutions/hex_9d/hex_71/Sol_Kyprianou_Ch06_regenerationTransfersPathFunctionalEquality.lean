-- Prove2me | solution 1 for Kyprianou.Ch06.regenerationTransfersPathFunctionalEquality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:59:36.920633+00:00
-- url     : https://prove2.me/submissions/75b1e80e-6612-455d-b593-7976e231e08c

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Equality between a raw path functional and a triple functional transfers
to the surviving shifted triple at any regenerative contact stop. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [MeasurableEq E] (P : Measure Omega)
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (hContact : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0)
    (H : (NNReal → ℝ) → E) (J : (NNReal → ℝ × ℝ × NNReal) → E)
    (hH : Measurable H) (hJ : Measurable J)
    (hEq : ∀ᵐ w ∂P, H (fun t => X t w) = J (OriginalLocalTimeTriple X L w)) :
    ∀ᵐ w ∂P, U w ≠ ⊤ →
      H (fun t => X ((U w).untopD 0+t) w-X ((U w).untopD 0) w) =
        J (ShiftedLocalTimeTriple X L U w) := by
  let B : Set (NNReal → ℝ × ℝ × NNReal) :=
    {z | H (fun t => (z t).1) ≠ J z}
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun
      (hH.comp (measurable_pi_lambda _ fun t => (measurable_pi_apply t).fst)) hJ).compl
  have hOrig : P {w | OriginalLocalTimeTriple X L w ∈ B} = 0 := by
    apply ae_iff.mp
    filter_upwards [hEq] with w hw
    exact hw
  have hA : @MeasurableSet Omega (InformationAtStop F U) univ := MeasurableSet.univ
  have h := hReg U hU hContact univ hA B hB
  rw [hOrig,mul_zero] at h
  apply ae_iff.mpr
  apply measure_mono_null _ h
  intro w hw
  obtain ⟨hu,he⟩ := Classical.not_imp.mp hw
  refine ⟨hu,mem_univ _,?_⟩
  change H (fun t => (ShiftedLocalTimeTriple X L U w t).1) ≠
    J (ShiftedLocalTimeTriple X L U w)
  rw [show (fun t => (ShiftedLocalTimeTriple X L U w t).1) =
    (fun t => X ((U w).untopD 0+t) w-X ((U w).untopD 0) w) from by
      funext t
      simp [ShiftedLocalTimeTriple,hu]]
  exact he
