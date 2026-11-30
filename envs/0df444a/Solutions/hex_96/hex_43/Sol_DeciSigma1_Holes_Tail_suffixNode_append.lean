-- Prove2me | solution 1 for DeciSigma1.Holes.Tail.suffixNode_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:50:45.802236+00:00
-- url     : https://prove2.me/submissions/9ca807af-b9ce-4eb5-9a2f-cf79f0a207b2

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_3d.hex_b9.Def_LeanPool_DeciSigma1_Arithmetic_DifferenceConstraints
public import Definitions.hex_9a.hex_96.Def_LeanPool_DeciSigma1_Words_Basic
public import Definitions.hex_bd.hex_8f.Def_LeanPool_DeciSigma1_Words_SuffixChains
public import Mathlib.Order.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_61.hex_c9.Def_LeanPool_DeciSigma1_Holes_Tail_Rays
public import Theorems.hex_90.hex_2c.Thm_DeciSigma1_Holes_Tail_dictSuffix_suffix
public import Theorems.hex_9d.hex_10.Thm_DeciSigma1_Holes_Tail_dictSuffix_mem
public import Theorems.hex_3b.hex_2a.Thm_DeciSigma1_Holes_Tail_length_le_length_dictSuffix
public import Theorems.hex_3e.hex_23.Thm_DeciSigma1_Holes_Tail_dictSuffix_eq
public import Theorems.hex_b1.hex_3e.Thm_DeciSigma1_Arithmetic_DifferenceSystem_weight_cons_cons
public import Theorems.hex_42.hex_ee.Thm_DeciSigma1_Arithmetic_DifferenceSystem_weight_nil
public import Theorems.hex_1c.hex_74.Thm_DeciSigma1_Arithmetic_DifferenceSystem_weight_singleton
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_20.hex_ee.Thm_DeciSigma1_Readers_Dominates_trans
public import Theorems.hex_25.hex_6e.Thm_DeciSigma1_Readers_FreshDominates_trans
public import Theorems.hex_3a.hex_85.Thm_DeciSigma1_Words_IsConjugate_trans
public import Theorems.hex_5a.hex_30.Thm_DeciSigma1_Words_Ray_length_suffixBeforeOnset
public import Theorems.hex_4a.hex_7b.Thm_DeciSigma1_Words_length_suffixOfLength
public import Theorems.hex_82.hex_83.Thm_DeciSigma1_runFrom_append
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Arithmetic.DifferenceSystem.weight_cons_cons
attribute [local simp] DeciSigma1.Arithmetic.DifferenceSystem.weight_nil
attribute [local simp] DeciSigma1.Arithmetic.DifferenceSystem.weight_singleton
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Words.Ray.length_suffixBeforeOnset
attribute [local simp] DeciSigma1.Words.length_suffixOfLength
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Tail
open DeciSigma1.Readers
open DeciSigma1.Words (pow)
open DeciSigma1.Readers.Table
variable {α S : Type} {k : ℕ}
variable [DecidableEq α] {D : Finset (List α)}
variable {T : Table α S k} {q0 : S} {x : List α} {B c c' : ℕ}
namespace DeciSigma1.Holes.Tail
theorem _root_.solution (T : Table α S k) (q0 : S) (hD : [] ∈ D) {u v : List α}
    (hB : ∀ r ∈ D, r.length ≤ v.length) :
    suffixNode T q0 D (u ++ v) = (dictSuffix D v, runFrom T.step (runFrom T.step q0 u)
      (v.take (v.length - (dictSuffix D v).length))) := by
  have hdv : dictSuffix D (u ++ v) = dictSuffix D v := by
    apply dictSuffix_eq hD ((dictSuffix_suffix D v).trans (List.suffix_append _ _))
      (dictSuffix_mem hD v)
    intro r hr hrD
    exact length_le_length_dictSuffix
      (List.suffix_of_suffix_length_le hr (List.suffix_append _ _) (hB r hrD)) hrD
  simp only [suffixNode, hdv]
  have := (dictSuffix_suffix D v).length_le
  rw [← runFrom_append, List.take_append, List.take_of_length_le (by simp; omega)]
  congr 3
  simp
  omega
end DeciSigma1.Holes.Tail
