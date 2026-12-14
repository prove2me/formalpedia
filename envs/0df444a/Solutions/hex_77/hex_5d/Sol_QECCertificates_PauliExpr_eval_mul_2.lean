-- Prove2me | solution 2 for QECCertificates.PauliExpr.eval_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:48.747158+00:00
-- url     : https://prove2.me/submissions/98fed65f-54b9-4c9a-9bad-f2a2fcdccc3e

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
theorem solution (a b : PauliExpr n) :
    eval (.mul a b) = fun i => Pauli.mul (eval a i) (eval b i) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold eval; try unfold mul; try unfold Pauli.mul; first | rfl | ring | abel | norm_num | simp_all | grind)
