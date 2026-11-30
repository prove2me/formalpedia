-- Prove2me | solution 1 for HsVirial.hardSphereActive_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:21:39.460198+00:00
-- url     : https://prove2.me/submissions/86e61260-45e7-4c0c-b191-eb42180f1baf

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
namespace HsVirial
theorem _root_.solution {k d : Nat}
    (r : AnchoredHSConfiguration k d) (i j : Fin (k + 1)) :
    hardSphereActive r s(i, j) = decide (‖r.1 i - r.1 j‖ < (1 : ℝ)) := by
  rfl
end HsVirial
