-- Prove2me | solution 1 for HsVirial.hardSphereConfiguration_mem_closedBall_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:40.359946+00:00
-- url     : https://prove2.me/submissions/a2275a66-1e58-48bc-a283-3939f8d89f88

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
import Theorems.hex_c9.hex_66.Thm_HsVirial_hardSpherePosition_norm_lt_of_connected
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
theorem _root_.solution
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    (hG : (overlapGraph (hardSphereActiveExact r)).Connected) :
    r ∈ closedBall (0 : HardSphereConfiguration k d) (k : ℝ) := by
  have hcoord : ∀ i : Fin (k - 1), ‖r i‖ < (k : ℝ) := by
    intro i
    simpa only [hardSpherePosition_free] using
      hardSpherePosition_norm_lt_of_connected r hG
        (hardSphereFreeParticleIndex i)
  have hnorm : ‖r‖ < (k : ℝ) := by
    have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    apply (pi_norm_lt_iff (Nat.cast_pos.mpr hkpos)).2
    exact hcoord
  rw [mem_closedBall, dist_zero_right]
  exact hnorm.le
end HsVirial
