-- Prove2me | solution 1 for HsVirial.hardSpherePairParent_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:11.339917+00:00
-- url     : https://prove2.me/submissions/b04da47b-7155-420a-89d5-65264dfd8d0a

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution : ∀ q p, hardSpherePairParent q = some p →
    @LT.lt _ hardSpherePairIndexOrder.toLT p q := by
  let lexOrd : LinearOrder ((Fin 2) ×ₗ (Fin 3)) :=
    @Prod.Lex.instLinearOrder (Fin 2) (Fin 3) inferInstance inferInstance
  intro q p h
  by_cases hq : q.1 = 0
  · simp [hardSpherePairParent, hq] at h
  · have hp : p = (0, q.2) := by
      simpa [hardSpherePairParent, hq] using h.symm
    subst p
    have hqpos : 0 < q.1 := Fin.pos_iff_ne_zero.mpr hq
    change @LT.lt ((Fin 2) ×ₗ (Fin 3)) lexOrd.toLT
      (toLex (0, q.2)) (toLex (q.1, q.2))
    rw [Prod.Lex.toLex_lt_toLex]
    left
    exact hqpos
end HsVirial
