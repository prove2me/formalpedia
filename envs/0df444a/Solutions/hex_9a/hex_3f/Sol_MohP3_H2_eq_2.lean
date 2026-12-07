-- Prove2me | solution 2 for MohP3.H2_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:25.884971+00:00
-- url     : https://prove2.me/submissions/2c5a0c5d-3d8a-4bb3-8bcb-c8b2de9cc635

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
