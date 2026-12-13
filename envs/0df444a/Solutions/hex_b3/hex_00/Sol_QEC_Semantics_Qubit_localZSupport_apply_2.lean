-- Prove2me | solution 2 for QEC.Semantics.Qubit.localZSupport_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:01:00.754482+00:00
-- url     : https://prove2.me/submissions/8278e0d9-fa2e-415c-8963-e1d0c930b772

import Mathlib
import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open QEC.Semantics.Qubit
open Classical
open scoped BigOperators ComplexOrder
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (s : Finset ι)
    (ψ : QubitRegister ι) (bits : Bitstring ι) :
    localZSupport s ψ bits = zSupportPhase s bits * ψ bits := by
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
  | (try unfold localZSupport; try unfold bits; try unfold zSupportPhase; first | rfl | simp_all | ring | omega | grind | aesop)
