-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereTreeFlatDifferenceLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:46.373814+00:00
-- url     : https://prove2.me/submissions/34433685-c7f6-4f3b-bc69-64e5aa93df00

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_b6.hex_28.Thm_HsVirial_measurePreserving_hardSphereParentDifferenceLinearMap
import Theorems.hex_8a.hex_70.Thm_HsVirial_hardSphereTreeFlatParent_lt

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurePreserving (hardSphereTreeFlatDifferenceLinearMap hT)
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ))
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)) := by
  let treeOrd : LinearOrder (Fin (k - 1)) :=
    hardSphereTreeIndexOrder (k := k) T hT
  letI : LinearOrder (Fin (k - 1)) := treeOrd
  letI : LT (Fin (k - 1)) := treeOrd.toLT
  letI : LE (Fin (k - 1)) := treeOrd.toLE
  letI : LinearOrder (Fin (k - 1) × Fin 3) := hardSphereTreeFlatIndexOrder hT
  exact measurePreserving_hardSphereParentDifferenceLinearMap _
    (hardSphereTreeFlatIndexOrder hT) (hardSphereTreeFlatParent_lt hT)
end HsVirial
