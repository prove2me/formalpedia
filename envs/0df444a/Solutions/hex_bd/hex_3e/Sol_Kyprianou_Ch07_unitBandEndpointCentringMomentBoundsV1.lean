-- Prove2me | solution 1 for Kyprianou.Ch07.unitBandEndpointCentringMomentBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:32:43.668592+00:00
-- url     : https://prove2.me/submissions/8a4dc7da-4c06-4ac3-bc7d-fda932a16bd0

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Pi : Measure ℝ) (Kp Kn : NNReal) :
    let Pi' := Pi.restrict (Icc (-1) 1) + (Kp : ENNReal) • Measure.dirac 1 + (Kn : ENNReal) • Measure.dirac (-1)
    Pi' (Icc (-1) 1)ᶜ = 0 ∧
    (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi') =
      (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (Kp : ENNReal) ∧
    ∀ x : ℝ, (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi) ≤
      (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi') := by
  dsimp only
  have hsubP : Ioc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hsubN : Ioo (-1:ℝ) 0 ⊆ Icc (-1:ℝ) 1 := fun z hz => ⟨hz.1.le, by linarith [hz.2]⟩
  have hmP : MeasurableSet (Ioc (0:ℝ) 1) := measurableSet_Ioc
  have hmN : MeasurableSet (Ioo (-1:ℝ) 0) := measurableSet_Ioo
  have hmC : MeasurableSet (Icc (-1:ℝ) 1) := measurableSet_Icc
  constructor
  · simp [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply, hmC.compl, Set.inter_comm]
  constructor
  · rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure,
      Measure.restrict_restrict hmP, inter_eq_left.mpr hsubP]
    rw [Measure.restrict_smul, Measure.restrict_smul]
    have hp : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Measure.dirac 1) = 1 := by
      rw [← lintegral_indicator hmP, lintegral_dirac]
      simp
    have hn : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Measure.dirac (-1)) = 0 := by
      rw [← lintegral_indicator hmP, lintegral_dirac]
      simp
    rw [lintegral_smul_measure, lintegral_smul_measure, hp, hn]
    simp
  · intro x
    rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure,
      Measure.restrict_restrict hmN, inter_eq_left.mpr hsubN]
    exact le_trans (le_add_right le_rfl) (le_add_right le_rfl)
