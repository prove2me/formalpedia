-- Prove2me | solution 1 for HsVirial.hardSphereFlatProductBallRegion_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:43.65265+00:00
-- url     : https://prove2.me/submissions/f1a99187-91ba-4eac-961a-160a55da1248

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_d2.hex_ba.Thm_HsVirial_hardSphereBlockBallRegion_eq_preimage
import Theorems.hex_21.hex_49.Thm_HsVirial_measurableSet_hardSphereBlockBallRegion
import Theorems.hex_00.hex_71.Thm_HsVirial_measurePreserving_hardSphereBlockToPositionEquiv
import Theorems.hex_40.hex_23.Thm_HsVirial_hardSphereProductBallRegion_volume
import Theorems.hex_2f.hex_67.Thm_HsVirial_measurableSet_hardSphereProductBallRegion
import Theorems.hex_79.hex_e4.Thm_HsVirial_measurePreserving_curry_pi


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (n : Nat) :
    (volume : Measure (Fin n × Fin 3 → ℝ)).real
        (hardSphereFlatProductBallRegion n) = hardSphereKappa ^ n := by
  let curryEquiv := MeasurableEquiv.curry (Fin n) (Fin 3) ℝ
  let hCurry : MeasurePreserving curryEquiv
      (volume : Measure (Fin n × Fin 3 → ℝ))
      (volume : Measure (Fin n → Fin 3 → ℝ)) := by
    exact (measurePreserving_curry_pi (μ := (volume : Measure ℝ))).symm
  let hBlock := measurePreserving_hardSphereBlockToPositionEquiv n
  have hblock_measure :
      (volume : Measure (Fin n → Fin 3 → ℝ))
          (hardSphereBlockBallRegion n) =
        (volume : Measure (Fin n → HSPosition 3))
          (hardSphereProductBallRegion n) := by
    rw [hardSphereBlockBallRegion_eq_preimage]
    calc
      (volume : Measure (Fin n → Fin 3 → ℝ))
          ((hardSphereBlockToPositionEquiv n) ⁻¹'
            hardSphereProductBallRegion n) =
          (Measure.map (hardSphereBlockToPositionEquiv n)
            (volume : Measure (Fin n → Fin 3 → ℝ)))
            (hardSphereProductBallRegion n) := by
        rw [Measure.map_apply (hardSphereBlockToPositionEquiv n).measurable
          (measurableSet_hardSphereProductBallRegion n)]
      _ = (volume : Measure (Fin n → HSPosition 3))
          (hardSphereProductBallRegion n) := by
        rw [hBlock.map_eq]
  have hflat_set : hardSphereFlatProductBallRegion n =
      curryEquiv ⁻¹' hardSphereBlockBallRegion n := by
    ext x
    change (∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => x (i, a)) ∈ Metric.ball (0 : HSPosition 3) 1) ↔
      ∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        ((curryEquiv x) i) ∈ Metric.ball (0 : HSPosition 3) 1
    rfl
  have hflat_measure :
      (volume : Measure (Fin n × Fin 3 → ℝ))
          (hardSphereFlatProductBallRegion n) =
        (volume : Measure (Fin n → Fin 3 → ℝ))
          (hardSphereBlockBallRegion n) := by
    rw [hflat_set]
    calc
      (volume : Measure (Fin n × Fin 3 → ℝ))
          (curryEquiv ⁻¹' hardSphereBlockBallRegion n) =
          (Measure.map curryEquiv
            (volume : Measure (Fin n × Fin 3 → ℝ)))
            (hardSphereBlockBallRegion n) := by
        rw [Measure.map_apply curryEquiv.measurable
          (measurableSet_hardSphereBlockBallRegion n)]
      _ = (volume : Measure (Fin n → Fin 3 → ℝ))
          (hardSphereBlockBallRegion n) := by
        rw [hCurry.map_eq]
  calc
    (volume : Measure (Fin n × Fin 3 → ℝ)).real
        (hardSphereFlatProductBallRegion n) =
      (volume : Measure (Fin n → Fin 3 → ℝ)).real
        (hardSphereBlockBallRegion n) := by
      exact congrArg ENNReal.toReal hflat_measure
    _ = (volume : Measure (Fin n → HSPosition 3)).real
        (hardSphereProductBallRegion n) := by
      exact congrArg ENNReal.toReal hblock_measure
    _ = hardSphereKappa ^ n := hardSphereProductBallRegion_volume n
end HsVirial
