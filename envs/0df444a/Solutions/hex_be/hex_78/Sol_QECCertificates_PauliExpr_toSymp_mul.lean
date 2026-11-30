-- Prove2me | solution 1 for QECCertificates.PauliExpr.toSymp_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:23:19.765231+00:00
-- url     : https://prove2.me/submissions/be4967bd-53a8-4f5d-9291-98ad780c3b7a

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
public import Theorems.hex_82.hex_67.Thm_QECCertificates_Pauli_mul_I_left
public import Theorems.hex_71.hex_e0.Thm_QECCertificates_Pauli_mul_I_right
public import Theorems.hex_37.hex_6f.Thm_QECCertificates_Pauli_mul_self
public import Theorems.hex_c5.hex_7d.Thm_QECCertificates_Pauli_symp_mul
public import Theorems.hex_11.hex_7b.Thm_QECCertificates_Pauli_anti_self
public import Theorems.hex_e0.hex_86.Thm_QECCertificates_sympWord_fst
public import Theorems.hex_32.hex_2c.Thm_QECCertificates_sympWord_snd
public import Theorems.hex_48.hex_62.Thm_QECCertificates_commutesWord_self
public import Theorems.hex_5b.hex_85.Thm_QECCertificates_PauliExpr_eval_one
public import Theorems.hex_77.hex_5d.Thm_QECCertificates_PauliExpr_eval_mul
public import Theorems.hex_24.hex_c3.Thm_QECCertificates_PauliExpr_toSymp_one
public import Theorems.hex_13.hex_63.Thm_QECCertificates_addSmul_apply
public import Theorems.hex_eb.hex_9b.Thm_QECCertificates_add_self
public import Theorems.hex_09.hex_ad.Thm_QECCertificates_mem_kerL
public import Theorems.hex_43.hex_7a.Thm_QECCertificates_mem_support
public import Theorems.hex_98.hex_d0.Thm_QECCertificates_rowReduceFrom_cons
public import Theorems.hex_c2.hex_c3.Thm_QECCertificates_rowReduceFrom_nil
attribute [local simp] QECCertificates.addSmul_apply
attribute [local simp] QECCertificates.add_self
attribute [local simp] QECCertificates.mem_kerL
attribute [local simp] QECCertificates.mem_support
attribute [local simp] QECCertificates.rowReduceFrom_cons
attribute [local simp] QECCertificates.rowReduceFrom_nil


attribute [local simp] QECCertificates.Pauli.mul_I_left
attribute [local simp] QECCertificates.Pauli.mul_I_right
attribute [local simp] QECCertificates.Pauli.mul_self
attribute [local simp] QECCertificates.Pauli.anti_self
attribute [local simp] QECCertificates.sympWord_fst
attribute [local simp] QECCertificates.sympWord_snd
attribute [local simp] QECCertificates.commutesWord_self
attribute [local simp] QECCertificates.PauliExpr.eval_one
attribute [local simp] QECCertificates.PauliExpr.eval_mul
attribute [local simp] QECCertificates.PauliExpr.toSymp_one

set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
open QECCertificates.PauliExpr
namespace QECCertificates.PauliExpr
theorem _root_.solution (a b : PauliExpr n) : toSymp (.mul a b) = toSymp a + toSymp b := by
  refine Prod.ext ?_ ?_ <;>
    · funext i
      simp only [toSymp, sympWord, eval_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pauli.symp_mul, Prod.fst_add, Prod.snd_add]
end QECCertificates.PauliExpr
