-- Prove2me | solution 1 for HsVirial.testMeasurePreserving_split3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:12.119377+00:00
-- url     : https://prove2.me/submissions/bfb57445-514f-4947-a84e-93adaf627f1e

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution : MeasurePreserving testSplit3 := by
  let e0 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have h0 : MeasurePreserving e0 :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : MeasurePreserving e1 :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2a : MeasurePreserving (MeasurableEquiv.refl ℝ) :=
    MeasurePreserving.id volume
  have h2b : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h2 : MeasurePreserving e2 := h2a.prod h2b
  change MeasurePreserving (e0.trans (e1.trans e2)) volume volume
  exact h0.trans (h1.trans h2)
end HsVirial
