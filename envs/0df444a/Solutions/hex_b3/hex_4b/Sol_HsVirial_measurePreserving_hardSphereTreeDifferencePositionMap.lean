-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereTreeDifferencePositionMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:01.743602+00:00
-- url     : https://prove2.me/submissions/306ca520-0cff-4c2d-8339-32b61fb20939

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_00.hex_71.Thm_HsVirial_measurePreserving_hardSphereBlockToPositionEquiv
import Theorems.hex_65.hex_62.Thm_HsVirial_measurePreserving_hardSphereTreeFlatDifferenceMap
import Theorems.hex_79.hex_e4.Thm_HsVirial_measurePreserving_curry_pi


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
    MeasurePreserving (hardSphereTreeDifferencePositionMap hT)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure (Fin (k - 1) → HSPosition 3)) := by
  let eCurry := MeasurableEquiv.curry (Fin (k - 1)) (Fin 3) ℝ
  have hCurry : MeasurePreserving eCurry
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ))
      (volume : Measure (Fin (k - 1) → Fin 3 → ℝ)) := by
    exact MeasurePreserving.symm eCurry.symm
      (measurePreserving_curry_pi (μ := (volume : Measure ℝ)))
  let hflat := measurePreserving_hardSphereTreeFlatDifferenceMap hT
  let hblock := measurePreserving_hardSphereBlockToPositionEquiv (k - 1)
  refine ⟨hblock.measurable.comp (hCurry.measurable.comp hflat.measurable), ?_⟩
  change Measure.map
      ((hardSphereBlockToPositionEquiv (k - 1)) ∘
        (eCurry ∘ hardSphereTreeFlatDifferenceMap hT)) volume = volume
  rw [← Measure.map_map hblock.measurable
      (hCurry.measurable.comp hflat.measurable),
    ← Measure.map_map hCurry.measurable hflat.measurable,
    hflat.map_eq, hCurry.map_eq, hblock.map_eq]
end HsVirial
