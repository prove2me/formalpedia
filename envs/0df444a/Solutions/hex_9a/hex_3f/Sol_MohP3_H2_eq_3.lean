-- Prove2me | solution 3 for MohP3.H2_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:17.885512+00:00
-- url     : https://prove2.me/submissions/775cee05-b5f7-4703-a3de-33d4b3366b96

module
public import Definitions.hex_a6.hex_db.Def_MohP3_Defs
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Definitions.hex_48.hex_77.Def_MohP3_Certificate
public import Theorems.hex_8e.hex_6f.Thm_MohP3_Gen_H2_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
theorem solution : H2 = (-12*y)*f1 + (27*x)*f2 + kappa*f3 := by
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
  | (try unfold kappa; first | rfl | ring | abel | norm_num | simp_all | grind)
