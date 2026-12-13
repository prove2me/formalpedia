-- Prove2me | solution 2 for QEC.Semantics.Qubit.localXSupport_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:27.181278+00:00
-- url     : https://prove2.me/submissions/60a9e269-3ddc-45d6-954b-0276db8f7fe7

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
    localXSupport s ψ bits = ψ (flipSupport s bits) := by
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
  | (try unfold localXSupport; try unfold bits; try unfold flipSupport; first | rfl | simp_all | ring | omega | grind | aesop)
