-- Prove2me | solution 1 for HsVirial.hardSphereEdgeDistance_lt_one_of_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:17.730538+00:00
-- url     : https://prove2.me/submissions/268d8b56-bb58-4fc4-a2ce-948f8050b5ea

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_15.hex_60.Thm_HsVirial_edgeSet_overlapGraph
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) {e : Sym2 (Fin k)}
    (he : e ∈ (overlapGraph (hardSphereActiveExact r)).edgeSet) :
    hardSphereEdgeDistance (hardSpherePosition r) e < (1 : ℝ) := by
  rw [edgeSet_overlapGraph] at he
  have hactive : activeEdge (hardSphereActiveExact r) e := by
    simpa [activeEdgeFinset] using he
  induction e using Sym2.ind with
  | h i j =>
    have htrue : hardSphereActiveExact r s(i, j) = true := hactive.2
    simpa [hardSphereEdgeDistance_mk, hardSphereActiveExact_mk] using
      (of_decide_eq_true htrue)
end HsVirial
