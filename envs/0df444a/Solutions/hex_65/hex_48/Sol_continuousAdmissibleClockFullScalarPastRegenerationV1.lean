-- Prove2me | solution 1 for continuousAdmissibleClockFullScalarPastRegenerationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:20:35.698304+00:00
-- url     : https://prove2.me/submissions/33ff6209-b240-400e-844e-688ba2df0ee2

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

private theorem earlierStopTimeMeasurableAtLaterStop
    {Ω : Type} (F : NNReal → MeasurableSpace Ω) (hF : Monotone F)
    (R T : Ω → WithTop NNReal) (hR : IsStopTime F R) (hT : IsStopTime F T)
    (hRT : ∀ w, R w ≤ T w) :
    @Measurable Ω (WithTop NNReal) (InformationAtStop F T) inferInstance R := by
  letI : MeasurableSpace Ω := InformationAtStop F T
  apply measurable_of_Iic
  intro q
  rcases eq_or_ne q ⊤ with hq | hq
  · simp [hq]
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hq
    subst q
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    by_cases h : r ≤ t
    · exact (hF h _ (hR r)).inter (hT t)
    · have he : R ⁻¹' Iic (r : WithTop NNReal) ∩ {w | T w ≤ (t : WithTop NNReal)} =
          {w | T w ≤ (t : WithTop NNReal)} := by
        apply inter_eq_right.mpr
        intro w hw
        exact (hRT w).trans (hw.trans (WithTop.coe_le_coe.mpr (le_of_not_ge h)))
      rw [he]
      exact hT t

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) (A : Set ({r : NNReal // r ≤ s} → WithTop NNReal))
    (hA : MeasurableSet A) (q : Nat → NNReal) (B : Set (Nat → WithTop NNReal))
    (hB : MeasurableSet B) :
    let τ (s : NNReal) (w : Ω) := inverseLocalTime L s w
    let R (s : NNReal) (w : Ω) := (τ s w).untopD 0
    P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A ∧
      (fun n => if τ (s+q n) w = ⊤ then ⊤ else (↑(R (s+q n) w - R s w): WithTop NNReal)) ∈ B} =
      P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A} *
        P {w | (fun n => τ (q n) w) ∈ B} := by
  dsimp only
  obtain ⟨T,hT,hAE,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness P F X L
      hX hL hCont s
  obtain ⟨G,_,hG,hGe⟩ := Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
    F hL.1 hL.2.1 L hL.2.2.1
  let V (r : {r : NNReal // r ≤ s}) (w : Ω) := min (G (r,w)) (T w)
  have hVstop (r : {r : NNReal // r ≤ s}) : IsStopTime F (V r) := by
    intro t
    have he : {w | V r w ≤ (t : WithTop NNReal)} =
        {w | G (r,w) ≤ (t : WithTop NNReal)} ∪ {w | T w ≤ (t : WithTop NNReal)} := by
      ext w; simp only [V,mem_setOf_eq,mem_union,min_le_iff]
    rw [he]
    exact (hG r t).union (hT t)
  let D : Set Ω := {w | (fun r => V r w) ∈ A}
  have hD : @MeasurableSet Ω (InformationAtStop F T) D := by
    letI : MeasurableSpace Ω := InformationAtStop F T
    apply (measurable_pi_lambda _ _ : Measurable (fun w => fun r => V r w)) hA
    intro r
    exact earlierStopTimeMeasurableAtLaterStop F hL.1.1 (V r) T (hVstop r) hT
      (fun w => min_le_right _ _)
  have he1 : ∀ᵐ w ∂P, w ∈ D ↔ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A := by
    filter_upwards [hAE,hL.2.2.2.1] with w hw hl
    change (fun r => V r w) ∈ A ↔ _
    have hei (r : {r : NNReal // r ≤ s}) : inverseLocalTime L r w ≤ inverseLocalTime L s w := by
      unfold inverseLocalTime
      apply sInf_le_sInf
      apply image_mono
      intro u hu
      exact r.property.trans_lt hu
    have hV : (fun r => V r w) = (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) := by
      funext r
      rw [show V r w = min (G (r,w)) (T w) from rfl,hGe w hl.2.1 r,hw,min_eq_left (hei r)]
    rw [hV]
  have hMeasure1 : P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A} := by
    apply measure_congr
    filter_upwards [he1] with w hw
    apply propext
    change (_ ∧ w ∈ D) ↔ (_ ∧ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A)
    rw [hw]
  rw [← hMeasure1, ← hReg D hD q B hB]
  apply measure_congr
  filter_upwards [he1] with w hw
  apply propext
  change (_ ∧ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧ _) ↔ (_ ∧ w ∈ D ∧ _)
  rw [hw]
