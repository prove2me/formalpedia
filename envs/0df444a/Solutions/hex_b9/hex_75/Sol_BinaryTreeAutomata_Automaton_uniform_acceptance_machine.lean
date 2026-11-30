-- Prove2me | solution 1 for BinaryTreeAutomata.Automaton.uniform_acceptance_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:59:12.790883+00:00
-- url     : https://prove2.me/submissions/b1140033-27ba-44a9-8edc-765faee0021b

import Mathlib
import Definitions.hex_98.hex_be.Def_BinaryTreeAutomata_ExplicitAutomata
import Theorems.hex_c3.hex_d7.Thm_BinaryTreeAutomata_Postfix_eval_postfix_tables
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords

namespace BinaryTreeAutomata
namespace Automaton

open TableTree
open OAI.ExactQuantumFactoring.BitStackProgram

private lemma mapped_state {L B α : Type} (A : Automaton L B) (f : A.State → α) (s : A.State) :
    (A.states.map f)[A.states.idxOf s]? = some (f s) := by
  rw [List.getElem?_map, List.getElem?_idxOf (A.complete s)]
  rfl

private theorem eval_tables {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.tables t).Evaluates (A.states.idxOf (A.eval t)) := by
  induction t with
  | leaf => exact .leaf _
  | node b l r il ir =>
    apply TableTree.Evaluates.branch il ir
    · exact mapped_state A _ _
    · exact mapped_state A _ _

private theorem eval_accepting {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.acceptingTables t).Evaluates (A.accept (A.eval t)).toNat := by
  apply TableTree.Evaluates.branch (eval_tables A t) (.leaf 0) rfl
  exact mapped_state A _ _

private lemma length_flatMap_bound {α β : Type} (xs : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ m) : (xs.flatMap f).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun x hx => h x (by simp [hx]))
    simpa [List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add a b

private theorem row_bound (row : List ℕ) (k : ℕ) (h : ∀ p ∈ row, p ≤ k) :
    (rowTokens row).length ≤ row.length*(k+2)+2 := by
  have hc := length_flatMap_bound row cellTokens (k+2) (by
    intro p hp
    simpa [cellTokens, Nat.add_assoc] using Nat.add_le_add_right (h p hp) 2)
  simp only [rowTokens,List.length_cons,List.length_append,List.length_nil]
  omega

private theorem table_bound {L B : Type} (A : Automaton L B) (b : B) :
    ((A.transitionTable b).flatMap rowTokens).length ≤
      A.states.length * (A.states.length*(A.states.length+2)+2) := by
  let k := A.states.length
  have h := length_flatMap_bound (A.transitionTable b) rowTokens (k*(k+2)+2) (by
    intro row hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    apply (row_bound _ k ?_).trans
    · simp [k]
    · intro p hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      exact Nat.le_of_lt (List.idxOf_lt_length_of_mem (A.complete _)))
  simpa [transitionTable,k] using h

private theorem tables_bound {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.tables t).tokens.length ≤ 4 * (A.states.length+1)^3 * t.nodes := by
  induction t with
  | leaf a =>
    have h := List.idxOf_lt_length_of_mem (A.complete (A.atLeaf a))
    simp [tables, TableTree.tokens, Term.nodes]
    nlinarith [Nat.zero_le A.states.length, Nat.zero_le (A.states.length^2),
      Nat.zero_le (A.states.length^3)]
  | node b l r il ir =>
    have h := table_bound A b
    simp only [tables,TableTree.tokens,List.length_append,List.length_cons,List.length_singleton,List.length_nil,Term.nodes]
    nlinarith [Nat.zero_le A.states.length, Nat.zero_le (A.states.length^2), Nat.zero_le (A.states.length^3)]

private theorem accepting_bound {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.acceptingTables t).tokens.length ≤ 16*(A.states.length+1)^3*(t.nodes+1) := by
  have ht := tables_bound A t
  let row := A.states.map fun x => (A.accept x).toNat
  have hr := row_bound row 1 (by
    intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    cases A.accept a <;> decide)
  have hl : row.length = A.states.length := by simp [row]
  change ((A.tables t).tokens ++ (TableTree.leaf 0).tokens ++
    (Token.branch :: ([row].flatMap rowTokens ++ [Token.blockEnd]))).length ≤ _
  simp only [TableTree.tokens, List.replicate_zero, List.nil_append, List.length_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
  nlinarith [Nat.zero_le A.states.length, Nat.zero_le (A.states.length^2),
    Nat.zero_le (A.states.length^3), Nat.zero_le (A.states.length^3*t.nodes),
    Nat.zero_le (A.states.length^2*t.nodes), Nat.zero_le (A.states.length*t.nodes)]

/-- A single machine accepts every explicit leaf-labelled, binary bottom-up automaton.
The bound accounts for all row and cell scans on the public three-bit token format. -/
theorem certified_uniform_acceptance_machine :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (A : Automaton L B) (t : Term L B),
      HMBinPacking.OutputsWithin M (A.acceptingTables t).encode [A.accept (A.eval t)]
        (32 * (A.states.length+1)^3 * (t.nodes+1)) := by
  obtain ⟨E, _, hE⟩ := Postfix.eval_postfix_tables
  obtain ⟨H,hH⟩ := BinaryTM2.run_bitstack_procedure Procedure.head
  obtain ⟨M,hM⟩ := BinaryTM2.compose_outputs_within E H
  refine ⟨M,?_⟩
  intro L B A t
  let T := A.acceptingTables t
  let b := A.accept (A.eval t)
  have h₁ := hE T b.toNat (eval_accepting A t)
  have hd : (stateWord b.toNat).headD false = b := by cases b <;> rfl
  have hl : (stateWord b.toNat).length ≤ 2 := by cases b <;> decide
  have h₂ : HMBinPacking.OutputsWithin H (stateWord b.toNat) [b] (2*(stateWord b.toNat).length+4) := by
    have hh : HMBinPacking.OutputsWithin H (stateWord b.toNat) [(stateWord b.toNat).headD false]
        (2*(stateWord b.toNat).length+4) := by
      simpa [Procedure.head, Procedure.boolCode,Nat.add_assoc] using hH (stateWord b.toNat)
    rwa [hd] at hh
  obtain ⟨run⟩ := hM _ _ _ _ _ h₁ h₂
  refine ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans ?_⟩⟩
  have hbound : T.tokens.length ≤ 16*(A.states.length+1)^3*(t.nodes+1) := accepting_bound A t
  have hone : 1 ≤ (A.states.length+1)^3*(t.nodes+1) := Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _)
  rw [Nat.mul_assoc] at hbound ⊢
  omega

end Automaton
end BinaryTreeAutomata

open BinaryTreeAutomata.Automaton
open BinaryTreeAutomata

theorem solution :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (A : Automaton L B) (t : Term L B),
      HMBinPacking.OutputsWithin M (A.acceptingTables t).encode [A.accept (A.eval t)]
        (32 * (A.states.length+1)^3 * (t.nodes+1)) := by
  apply BinaryTreeAutomata.Automaton.certified_uniform_acceptance_machine <;> assumption
