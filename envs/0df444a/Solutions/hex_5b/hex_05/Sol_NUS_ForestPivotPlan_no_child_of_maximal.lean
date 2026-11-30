-- Prove2me | solution 1 for NUS.ForestPivotPlan.no_child_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:54:41.344785+00:00
-- url     : https://prove2.me/submissions/a22f3fd7-87b5-46c3-a86e-1430402366be

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) {w : V}
    (hv : ∀ u z, plan.parent u = some z →
      plan.rank (some u) ≤ plan.rank (some w)) (u : V) :
    plan.parent u ≠ some (some w) := by
  intro hu
  have hlt := plan.decreases u (some w) hu
  have hle := hv u (some w) hu
  omega
end NUS.ForestPivotPlan
