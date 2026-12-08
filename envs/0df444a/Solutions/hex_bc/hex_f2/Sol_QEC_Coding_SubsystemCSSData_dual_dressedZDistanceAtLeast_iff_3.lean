-- Prove2me | solution 3 for QEC.Coding.SubsystemCSSData.dual_dressedZDistanceAtLeast_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:35.808385+00:00
-- url     : https://prove2.me/submissions/d4f4a00b-e15a-440e-addc-d5190fb0dc51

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
theorem solution
    (D : SubsystemCSSData i0 i1 i2 LogicalZ LogicalX) (d : Nat) :
    D.dual.DressedZDistanceAtLeast d ↔ D.DressedXDistanceAtLeast d := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold D.dual.DressedZDistanceAtLeast; try unfold D.DressedXDistanceAtLeast; first | tauto | simp_all | grind | aesop)
