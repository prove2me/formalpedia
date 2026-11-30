-- Prove2me | solution 1 for HsVirial.measurable_hardSphereActiveExact_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:27:03.301567+00:00
-- url     : https://prove2.me/submissions/103ba422-a462-4e65-b346-6578371e1661

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_f8.hex_05.Thm_HsVirial_continuous_hardSpherePosition
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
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
    (e : Sym2 (Fin k)) :
    Measurable
      (fun r : HardSphereConfiguration k d => hardSphereActiveExact r e) := by
  induction e using Sym2.ind with
  | h i j =>
    rw [show (fun r => hardSphereActiveExact r s(i, j)) =
      (fun r => decide
        (‖hardSpherePosition r i - hardSpherePosition r j‖ < (1 : ℝ))) by
        funext r
        rfl]
    apply measurable_to_bool
    have hset : MeasurableSet {r : HardSphereConfiguration k d |
        ‖hardSpherePosition r i - hardSpherePosition r j‖ < (1 : ℝ)} := by
      change MeasurableSet ((fun r : HardSphereConfiguration k d =>
        ‖hardSpherePosition r i - hardSpherePosition r j‖) ⁻¹' Iio (1 : ℝ))
      apply MeasurableSet.preimage measurableSet_Iio
      exact (continuous_norm.comp
        ((continuous_hardSpherePosition i).sub
          (continuous_hardSpherePosition j))).measurable
    simpa [Set.preimage, Set.mem_singleton_iff] using hset
end HsVirial
