-- Prove2me | solution 1 for P010.splitPrimePairs_pair_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T19:40:00.095105+00:00
-- url     : https://prove2.me/submissions/322d7609-2f8f-4d7c-856a-fe7236ba075a

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
public import Theorems.hex_61.hex_b2.Thm_P010_splitPrimePairs_recompose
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
theorem _root_.solution (ps : List ℕ) (pair : ℕ × ℕ)
    (hp : pair ∈ (splitPrimePairs ps).1) :
    pair.1 ∈ ps ∧ pair.2 ∈ ps := by
  have hrec := splitPrimePairs_recompose ps
  have hleft : pair.1 ∈
      (splitPrimePairs ps).1.flatMap (fun pq => [pq.1, pq.2]) := by
    apply List.mem_flatMap.mpr
    exact ⟨pair, hp, by simp⟩
  have hright : pair.2 ∈
      (splitPrimePairs ps).1.flatMap (fun pq => [pq.1, pq.2]) := by
    apply List.mem_flatMap.mpr
    exact ⟨pair, hp, by simp⟩
  constructor
  · rw [← hrec]
    exact List.mem_append.mpr (Or.inl hleft)
  · rw [← hrec]
    exact List.mem_append.mpr (Or.inl hright)
end P010
