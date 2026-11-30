-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalTerminalExcursionAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:51:21.002879+00:00
-- url     : https://prove2.me/submissions/babbfa7e-fe45-448a-9ad1-5d17a183c437

import Theorems.hex_bf.hex_d6.Thm_Kyprianou_Ch06_Bridges_randomLabelIndexedExcursionAEMeasurableV2
import Theorems.hex_d1.hex_11.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeAEMeasurableV2
import Theorems.hex_4c.hex_0d.Thm_Kyprianou_Ch06_Bridges_randomLevelLeftInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_d1.hex_39.Thm_Kyprianou_Ch06_Bridges_randomTimeEvaluationAEMeasurableV2
import Theorems.hex_03.hex_eb.Thm_Kyprianou_Ch06_Bridges_excursionDepthDenseCoordinatesV2
import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
import Theorems.hex_5f.hex_bf.Thm_Kyprianou_Ch06_finiteTotalLocalTimeAttainedV2
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

/-- Measurability of the terminal excursion mark. -/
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
    AEMeasurable (terminalExcursionV2 X L) P := by
  classical
  have hv := canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  rcases hLocal with ⟨hF,hR,hA,hGood,hNontriv,hReg,hRegular,hIrregular⟩
  letI : P.IsComplete := Measure.isComplete_iff.mpr
    (fun A h => hF.2 0 A (hComplete 0 A h))
  have hL (t : NNReal) : Measurable (L t) := (hA t).mono (hF.2 t) le_rfl
  have hm : ∀ᵐ w ∂P, Monotone (fun t => L t w) := hGood.mono fun _ h => h.2.1
  let k := totalLocalTimeV2 L
  have hk := Bridges.totalLocalTimeAEMeasurableV2 P L (fun n => (hL n).aemeasurable) hm
  let s := fun w => (k w).untopD 0
  have hs : AEMeasurable s P := (WithTop.measurable_untopD 0).comp_aemeasurable hk
  have hmark := Bridges.randomLabelIndexedExcursionAEMeasurableV2 P X hX L s hL hs hm
    (hv.mono fun w h => h (s w))
  have hinst : (instMeasurableOptionExcursionV2 : MeasurableSpace (Option ExcursionMarkV2)) =
      instMeasurableSpaceOption_definitions := by
    apply MeasurableSpace.ext
    intro A
    unfold instMeasurableOptionExcursionV2 instMeasurableSpaceOption_definitions
    rw [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_comap]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨Sum.swap ⁻¹' B, ?_, ?_⟩
      · exact hB.preimage (measurable_fun_sum measurable_inr measurable_inl)
      · ext a
        cases a <;> rfl
    · rintro ⟨B, hB, rfl⟩
      refine ⟨Sum.swap ⁻¹' B, ?_, ?_⟩
      · exact hB.preimage (measurable_fun_sum measurable_inr measurable_inl)
      · ext a
        cases a <;> rfl
  have hc : @Measurable Omega (Option ExcursionMarkV2) _ instMeasurableOptionExcursionV2
      (fun w => indexedExcursionV2 X L (s w) w) :=
    (@aemeasurable_iff_measurable Omega (Option ExcursionMarkV2) _
      instMeasurableOptionExcursionV2 _ P _).mp hmark
  have hmark' : Measurable (fun w => indexedExcursionV2 X L (s w) w) := by
    rw [← hinst]
    exact hc
  apply Measurable.aemeasurable
  exact Measurable.ite (measurableSet_eq_fun (aemeasurable_iff_measurable.mp hk) measurable_const)
    measurable_const hmark'
