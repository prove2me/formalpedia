-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereTreeFlatDifferenceMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:22.492774+00:00
-- url     : https://prove2.me/submissions/57ba9088-cb95-40aa-bcbd-e2314e95aeb1

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_8e.hex_fb.Thm_HsVirial_measurePreserving_hardSphereTreeFlatDifferenceLinearMap
import Theorems.hex_05.hex_15.Thm_HsVirial_measurePreserving_hardSphereCoordinateEquiv

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurePreserving (hardSphereTreeFlatDifferenceMap hT)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)) := by
  let hcoord := measurePreserving_hardSphereCoordinateEquiv k
  let hdiff := measurePreserving_hardSphereTreeFlatDifferenceLinearMap hT
  refine ⟨hdiff.measurable.comp hcoord.measurable, ?_⟩
  change Measure.map
      ((hardSphereTreeFlatDifferenceLinearMap hT) ∘
        (hardSphereCoordinateEquiv k)) volume = volume
  rw [← Measure.map_map hdiff.measurable hcoord.measurable,
    hcoord.map_eq, hdiff.map_eq]
end HsVirial
