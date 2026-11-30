-- Prove2me | solution 1 for QECCertificates.readOff_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:04:05.430087+00:00
-- url     : https://prove2.me/submissions/3da35cf9-5977-4980-89b8-85dbc0e32be1

module
public import Definitions.hex_17.hex_a1.Def_LeanPool_QECCertificates_GF2_RankCertificate
public import Definitions.hex_e4.hex_c7.Def_LeanPool_QECCertificates_GF2_Canonical
public import Theorems.hex_f0.hex_3d.Thm_QECCertificates_readOff_nil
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


attribute [local simp] QECCertificates.readOff_nil

set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution (D : List (PivRow n)) (c : ZMod 2) (x : Vec n) :
    readOff D (c • x) = c • readOff D x := by
  simp only [readOff]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun ri _ => by
    rw [Pi.smul_apply, smul_eq_mul, smul_smul]
end QECCertificates
