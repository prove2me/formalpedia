-- Prove2me | solution 1 for P010.coreIndices_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T19:52:45.009348+00:00
-- url     : https://prove2.me/submissions/0a8ae9e3-1f0d-4640-901a-e1bea4a74da0

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
public import Theorems.hex_01.hex_28.Thm_P010_coreIndices_nodup
public import Theorems.hex_f9.hex_2a.Thm_P010_coreIndices_toFinset
public import Theorems.hex_bf.hex_d7.Thm_Nat_Prime_maxPrimeFac_eq_self
public import Theorems.hex_6c.hex_13.Thm_Nat_maxPrimeFac_eq_self_iff
public import Theorems.hex_cc.hex_b7.Thm_Nat_maxPrimeFac_one
public import Theorems.hex_63.hex_52.Thm_Nat_maxPrimeFac_pow
public import Theorems.hex_b7.hex_a4.Thm_Nat_maxPrimeFac_zero
public import Theorems.hex_30.hex_4d.Thm_Nat_one_le_maxPrimeFac_iff
public import Theorems.hex_62.hex_fc.Thm_Nat_one_lt_maxPrimeFac_iff
attribute [local simp] Nat.Prime.maxPrimeFac_eq_self
attribute [local simp] Nat.maxPrimeFac_eq_self_iff
attribute [local simp] Nat.maxPrimeFac_one
attribute [local simp] Nat.maxPrimeFac_pow
attribute [local simp] Nat.maxPrimeFac_zero
attribute [local simp] Nat.one_le_maxPrimeFac_iff
attribute [local simp] Nat.one_lt_maxPrimeFac_iff



set_option autoImplicit true
@[expose] public section
public section
open P010
namespace P010
theorem _root_.solution (n : ℕ) (hn : 12 ≤ n) :
    (coreIndices n).Perm (n / 3).primesLE.toList := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
    (coreIndices_nodup n hn) (Finset.nodup_toList _)
  simpa using coreIndices_toFinset n hn
end P010
