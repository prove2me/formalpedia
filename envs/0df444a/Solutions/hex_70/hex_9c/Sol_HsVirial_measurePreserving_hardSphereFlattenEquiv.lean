-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereFlattenEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:34.153555+00:00
-- url     : https://prove2.me/submissions/4d5e0a08-1215-4495-b418-72e4b9892e2f

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Theorems.hex_79.hex_e4.Thm_HsVirial_measurePreserving_curry_pi

set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (k d : Nat) :
    MeasurePreserving (hardSphereFlattenEquiv k d)
      (volume : Measure (HardSphereConfiguration k d))
      (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) * d)))) := by
  let e₁ := MeasurableEquiv.piCongrRight
    (fun _ : Fin (k - 1) =>
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
  let e₂ := (MeasurableEquiv.curry (Fin (k - 1)) (Fin d) ℝ).symm
  let e₃ := MeasurableEquiv.piCongrLeft
    (fun _ : Fin ((k - 1) * d) => ℝ) (hardSphereIndexEquiv k d)
  let e₄ := MeasurableEquiv.toLp 2 (Fin ((k - 1) * d) → ℝ)
  have h₁ : MeasurePreserving e₁
      (volume : Measure (HardSphereConfiguration k d))
      (volume : Measure (Fin (k - 1) → Fin d → ℝ)) := by
    exact volume_preserving_pi
      (fun _ : Fin (k - 1) =>
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have h₂ : MeasurePreserving e₂
      (volume : Measure (Fin (k - 1) → Fin d → ℝ))
      (volume : Measure (Fin (k - 1) × Fin d → ℝ)) := by
    exact measurePreserving_curry_pi (μ := (volume : Measure ℝ))
  have h₃ : MeasurePreserving e₃
      (volume : Measure (Fin (k - 1) × Fin d → ℝ))
      (volume : Measure (Fin ((k - 1) * d) → ℝ)) := by
    exact volume_measurePreserving_piCongrLeft
      (fun _ : Fin ((k - 1) * d) => ℝ) (hardSphereIndexEquiv k d)
  have h₄ : MeasurePreserving e₄
      (volume : Measure (Fin ((k - 1) * d) → ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) * d)))) := by
    exact PiLp.volume_preserving_toLp _
  change MeasurePreserving (e₁.trans (e₂.trans (e₃.trans e₄))) volume volume
  exact h₁.trans (h₂.trans (h₃.trans h₄))
end HsVirial
