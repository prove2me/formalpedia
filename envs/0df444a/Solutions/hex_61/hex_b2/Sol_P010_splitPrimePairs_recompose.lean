-- Prove2me | solution 1 for P010.splitPrimePairs_recompose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T19:33:56.190186+00:00
-- url     : https://prove2.me/submissions/feddadbf-048c-482b-8d31-5035b8d1758f

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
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
theorem _root_.solution :
    ∀ ps : List ℕ,
      (splitPrimePairs ps).1.flatMap (fun pq => [pq.1, pq.2]) ++
        (splitPrimePairs ps).2.toList = ps := by
  intro ps
  induction ps using List.twoStepInduction with
  | nil => rfl
  | singleton p => rfl
  | cons_cons p q rest ih =>
      simp only [splitPrimePairs, List.flatMap_cons, List.append_assoc]
      simpa using congrArg (fun t => p :: q :: t) ih
end P010
