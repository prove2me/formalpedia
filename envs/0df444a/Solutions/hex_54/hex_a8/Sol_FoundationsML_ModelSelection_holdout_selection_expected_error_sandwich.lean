-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_expected_error_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:57.338772+00:00
-- url     : https://prove2.me/submissions/e2e11406-c822-4a83-8353-3e85f23c3e8e

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_0a.hex_ae.Thm_FoundationsML_ModelSelection_holdout_min_validation_error_optimism
import Theorems.hex_3c.hex_34.Thm_FoundationsML_ModelSelection_holdout_selected_expected_error_le

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) :
    ∫ S, EmpiricalError S c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
        ⨅ j, GeneralizationError D c (g j) ∧
      ⨅ j, GeneralizationError D c (g j) ≤
        ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ∧
      ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
        (⨅ j, GeneralizationError D c (g j)) + Real.sqrt (Real.log K / (2 * m)) := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hR01 : ∀ j, 0 ≤ GeneralizationError D c (g j) ∧ GeneralizationError D c (g j) ≤ 1 := by
    intro j
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  -- the validation error of the selected candidate is the minimum
  have hmin : ∀ S : Fin m → X, EmpiricalError S c (g (sel S)) = ⨅ j, EmpiricalError S c (g j) := by
    intro S
    apply le_antisymm
    · exact le_ciInf (fun j => hsel S j)
    · exact ciInf_le (f := fun j => EmpiricalError S c (g j)) (Set.finite_range _).bddBelow (sel S)
  have h1 := (holdout_min_validation_error_optimism D c K hK g hA m hm).1
  have h3 := holdout_selected_expected_error_le D c K hK g hA m hm sel hsel_meas hsel
  refine ⟨?_, ?_, h3⟩
  · simp_rw [hmin]; linarith
  · have hRm : Measurable (fun S => GeneralizationError D c (g (sel S))) :=
      (Measurable.of_discrete (f := fun j => GeneralizationError D c (g j))).comp hsel_meas
    have hint : Integrable (fun S => GeneralizationError D c (g (sel S))) μ :=
      Integrable.of_bound hRm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun S => by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hR01 (sel S)]))
    calc ⨅ j, GeneralizationError D c (g j) = ∫ _S, (⨅ j, GeneralizationError D c (g j)) ∂μ := by
          rw [integral_const]; simp
      _ ≤ ∫ S, GeneralizationError D c (g (sel S)) ∂μ :=
          integral_mono (integrable_const _) hint (fun S =>
            ciInf_le (f := fun j => GeneralizationError D c (g j)) (Set.finite_range _).bddBelow
              (sel S))
