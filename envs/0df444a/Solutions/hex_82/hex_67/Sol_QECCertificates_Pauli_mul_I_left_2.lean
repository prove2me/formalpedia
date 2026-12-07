-- Prove2me | solution 2 for QECCertificates.Pauli.mul_I_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:05:54.033633+00:00
-- url     : https://prove2.me/submissions/aa521bda-af97-4a62-9656-15ef6891602f

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
open QECCertificates.Pauli
theorem solution (p : Pauli) : mul .I p = p := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
