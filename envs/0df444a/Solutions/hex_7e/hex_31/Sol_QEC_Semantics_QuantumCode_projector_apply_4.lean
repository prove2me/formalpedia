-- Prove2me | solution 4 for QEC.Semantics.QuantumCode.projector_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:11.717183+00:00
-- url     : https://prove2.me/submissions/e86f4364-985c-460c-b6b1-ac19a8208df8

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped ComplexOrder
noncomputable section
open QEC.Semantics.QuantumCode
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
theorem solution (C : QuantumCode H) (v : H) :
    C.projector v = C.carrier.starProjection v := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold C.projector; try unfold C.carrier.starProjection; first | rfl | simp_all | ring | omega | grind | aesop)
