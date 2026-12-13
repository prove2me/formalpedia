-- Prove2me | solution 2 for HsVirial.measurable_nbcRegion_indicator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:38.53758+00:00
-- url     : https://prove2.me/submissions/b1020dc3-6634-457c-92c4-6dd65ef585c3

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
theorem solution {X : Type*}
    [MeasurableSpace X]
    (active : X → Sym2 V → Bool) {T : Finset (Sym2 V)}
    (_hT : T ∈ treeUniverse) (hmeas : MeasurableSet (nbcRegion active T)) :
    Measurable ((nbcRegion active T).indicator (fun _ : X => (1 : ℝ≥0∞))) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
