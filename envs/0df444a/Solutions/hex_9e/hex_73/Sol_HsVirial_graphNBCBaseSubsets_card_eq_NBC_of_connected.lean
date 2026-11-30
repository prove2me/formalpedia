-- Prove2me | solution 1 for HsVirial.graphNBCBaseSubsets_card_eq_NBC_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:21.449257+00:00
-- url     : https://prove2.me/submissions/5d7f608f-bf09-4f8b-9fec-235996a412dc

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_0c.hex_b8.Thm_HsVirial_graphNBCTreeSubsets_eq_graphNBCBaseSubsets_of_connected

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} (hG : G.Connected) :
    (graphNBCBaseSubsets G).card = NBC G := by
  rw [← graphNBCTreeSubsets_eq_graphNBCBaseSubsets_of_connected hG]
  rfl
end HsVirial
