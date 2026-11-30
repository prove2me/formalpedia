-- Prove2me | solution 1 for HsVirial.hardSphereConfiguration_mem_closedBall_of_region
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:20.362755+00:00
-- url     : https://prove2.me/submissions/8bf2c60c-ff98-4988-b9c8-5db8980387b2

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_8f.hex_37.Thm_HsVirial_hardSphereConfiguration_mem_closedBall_of_connected
import Theorems.hex_73.hex_70.Thm_HsVirial_fromEdgeSet_le_of_graphForest


set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    {T : Finset (Sym2 (Fin k))}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := d)) T) :
    r ∈ closedBall (0 : HardSphereConfiguration k d) (k : ℝ) := by
  change IsExplicitNBCTree (overlapGraph (hardSphereActiveExact r)) T at hr
  have hle : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))) ≤
      overlapGraph (hardSphereActiveExact r) :=
    fromEdgeSet_le_of_graphForest hr.1
  exact hardSphereConfiguration_mem_closedBall_of_connected r
    (hr.2.1.mono hle)
end HsVirial
