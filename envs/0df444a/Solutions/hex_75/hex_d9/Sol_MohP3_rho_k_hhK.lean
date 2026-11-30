-- Prove2me | solution 1 for MohP3.rho_k_hhK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:26:46.512248+00:00
-- url     : https://prove2.me/submissions/93029de5-757a-4d1e-b70e-0c4801f5592f

module
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
public import Definitions.hex_af.hex_42.Def_MohP3_IndependenceK
public import Definitions.hex_08.hex_01.Def_MohP3_GlobalK
public import Theorems.hex_9e.hex_24.Thm_MohP3_rho_k_C
public import Theorems.hex_69.hex_0c.Thm_MohP3_rho_k_xk
public import Theorems.hex_ab.hex_4a.Thm_MohP3_rho_k_yk
public import Theorems.hex_bf.hex_b4.Thm_MohP3_rho_k_zk
public import Theorems.hex_ca.hex_be.Thm_MohP3_iotaK_X
public import Theorems.hex_eb.hex_04.Thm_MohP3_iotaK_C
attribute [local simp] MohP3.rho_k_C
attribute [local simp] MohP3.rho_k_xk
attribute [local simp] MohP3.rho_k_yk
attribute [local simp] MohP3.rho_k_zk
attribute [local simp] MohP3.iotaK_X
attribute [local simp] MohP3.iotaK_C

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
variable (k : Type*) [Field k] [CharZero k]
omit [CharZero k]
namespace MohP3
theorem _root_.solution (i : Fin 8) : rho_k k (hhK k i) = K.vvK k i := by
  fin_cases i <;> simp [hhK, Gen.hh, K.vvK, xk, yk, zk, rho_k] <;> ring
end MohP3
