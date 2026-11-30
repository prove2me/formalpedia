-- Prove2me | solution 1 for HsVirial.hardSphereTreeFlatParent_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:32.635632+00:00
-- url     : https://prove2.me/submissions/eb8dea7f-733d-4e6e-ae60-f5107eaafddc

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
import Theorems.hex_eb.hex_3f.Thm_HsVirial_hardSphereTreeParent_index_lt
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
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    ∀ q p, hardSphereTreeFlatParent hT q = some p →
      @LT.lt _ (hardSphereTreeFlatIndexOrder hT).toLT p q := by
  let treeOrd : LinearOrder (Fin (k - 1)) :=
    hardSphereTreeIndexOrder (k := k) T hT
  letI : LinearOrder (Fin (k - 1)) := treeOrd
  letI : LT (Fin (k - 1)) := treeOrd.toLT
  letI : LE (Fin (k - 1)) := treeOrd.toLE
  let lexOrd : LinearOrder ((Fin (k - 1)) ×ₗ (Fin 3)) :=
    @Prod.Lex.instLinearOrder (Fin (k - 1)) (Fin 3) treeOrd inferInstance
  intro q p hqp
  unfold hardSphereTreeFlatParent at hqp
  cases hparent : hardSphereTreeParentFreeIndex hT q.1 with
  | none => simp [hparent] at hqp
  | some parent =>
    simp [hparent] at hqp
    obtain rfl := hqp
    have hroot : hardSphereTreeParent hT q.1 ≠ 0 := by
      intro hzero
      simp [hardSphereTreeParentFreeIndex, hzero] at hparent
    have hparent_eq :
        hardSphereFreeIndex (hardSphereTreeParent hT q.1) hroot = parent := by
      simpa [hardSphereTreeParentFreeIndex, hroot] using hparent
    have hlt := hardSphereTreeParent_index_lt hT q.1 hroot
    change @LT.lt ((Fin (k - 1)) ×ₗ (Fin 3)) lexOrd.toLT
      (toLex (parent, q.2)) (toLex (q.1, q.2))
    rw [@Prod.Lex.toLex_lt_toLex (Fin (k - 1)) (Fin 3)
      treeOrd.toLT (inferInstance : LT (Fin 3))]
    exact Or.inl (by simpa [hparent_eq] using hlt)
end HsVirial
