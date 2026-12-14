-- Prove2me | solution 2 for QECCertificates.PauliExpr.eval_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:03.887678+00:00
-- url     : https://prove2.me/submissions/b33a4e4f-1ad1-44c9-b81e-04fb00e22e45

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
open QECCertificates.PauliExpr
theorem solution : eval (.one : PauliExpr n) = fun _ => Pauli.I := by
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
  | (try unfold PauliExpr; try unfold Pauli.I; first | rfl | simp_all | ring | omega | grind | aesop)
