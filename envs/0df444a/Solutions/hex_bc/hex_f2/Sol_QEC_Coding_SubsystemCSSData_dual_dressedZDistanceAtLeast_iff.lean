-- Prove2me | solution 1 for QEC.Coding.SubsystemCSSData.dual_dressedZDistanceAtLeast_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T08:54:46.317075+00:00
-- url     : https://prove2.me/submissions/12c67f53-3d3d-40e2-ae8e-d28d20bbd0eb

import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_af.hex_ca.Def_QEC_Coding_CSS_Subsystem
import Definitions.hex_dc.hex_24.Def_QEC_Coding_CSS_SubsystemDual

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.SubsystemCSSData
universe u v
variable {i0 i1 i2 : Type u} {LogicalZ LogicalX : Type v}
variable [Fintype i0] [Fintype i1] [Fintype i2]
variable [AddCommGroup LogicalZ] [Module (ZMod 2) LogicalZ]
variable [AddCommGroup LogicalX] [Module (ZMod 2) LogicalX]
variable [Module.Finite (ZMod 2) LogicalZ]
variable [Module.Finite (ZMod 2) LogicalX]
namespace QEC.Coding.SubsystemCSSData
theorem _root_.solution
    (D : SubsystemCSSData i0 i1 i2 LogicalZ LogicalX) (d : Nat) :
    D.dual.DressedZDistanceAtLeast d ↔ D.DressedXDistanceAtLeast d := by
  rfl
end QEC.Coding.SubsystemCSSData
