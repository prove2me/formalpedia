-- Prove2me | solution 3 for QECCertificates.mem_spanL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:42.703996+00:00
-- url     : https://prove2.me/submissions/bb0f894b-fe64-4dcb-b939-84fb3ca30a5e

module
public import Definitions.hex_34.hex_8b.Def_LeanPool_QECCertificates_RowspaceKernel
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution {L : List (Vec n)} {x : Vec n} :
    x ∈ spanL L ↔ x ∈ Submodule.span (ZMod 2) {y | y ∈ L} := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold spanL; try unfold Submodule.span; try unfold ZMod; first | tauto | simp_all | grind | aesop)
