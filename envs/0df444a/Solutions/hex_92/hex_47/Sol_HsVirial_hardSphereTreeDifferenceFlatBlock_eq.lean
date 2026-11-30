-- Prove2me | solution 1 for HsVirial.hardSphereTreeDifferenceFlatBlock_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:17.484199+00:00
-- url     : https://prove2.me/submissions/7841fdb0-911f-4371-82e4-f54343ba12ea

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_7c.hex_68.Thm_HsVirial_hardSphereParentDifferenceLinearMap_apply
import Theorems.hex_82.hex_67.Thm_HsVirial_hardSphereCoordinateEquiv_apply
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_35.hex_53.Thm_HsVirial_hardSphereFreeParticleIndex_freeIndex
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
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (r : HardSphereConfiguration k 3) (i : Fin (k - 1)) :
    (fun a => hardSphereTreeFlatDifferenceLinearMap hT
      (hardSphereCoordinateEquiv k r) (i, a)) =
      (fun a => hardSphereTreeDifference hT r i a) := by
  by_cases hp : hardSphereTreeParent hT i = 0
  · funext a
    simp [hardSphereTreeFlatDifferenceLinearMap,
      hardSphereParentDifferenceLinearMap_apply,
      hardSphereTreeFlatParent, hardSphereTreeParentFreeIndex, hp,
      hardSphereCoordinateEquiv_apply, hardSphereTreeDifference,
      hardSpherePosition_zero]
  · let p := hardSphereFreeIndex (hardSphereTreeParent hT i) hp
    have hpdef : hardSphereTreeParentFreeIndex hT i = some p := by
      simp [hardSphereTreeParentFreeIndex, hp, p]
    have hpos : hardSpherePosition r (hardSphereTreeParent hT i) = r p := by
      rw [show hardSphereTreeParent hT i = hardSphereFreeParticleIndex p by
        symm
        exact hardSphereFreeParticleIndex_freeIndex
          (hardSphereTreeParent hT i) hp]
      simp
    funext a
    simp [hardSphereTreeFlatDifferenceLinearMap,
      hardSphereParentDifferenceLinearMap_apply,
      hardSphereTreeFlatParent, hpdef, hardSphereCoordinateEquiv_apply,
      hardSphereTreeDifference, hpos, p]
end HsVirial
