-- Prove2me | solution 1 for ssc_tm_bounded_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:59.913327+00:00
-- url     : https://prove2.me/submissions/939ec96a-c00a-4c03-aa86-86a45e927a7b

import Definitions.hex_85.hex_19.Def_SscWorkflowBracket
import Theorems.hex_3d.hex_3d.Thm_ssc_tm_stack_execute

open Ssc Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

/-- Compile a finite routine with separate time and space bounds to one four-symbol TM.
A factor from the number of visits to a subproblem contributes only to the time. -/
theorem solution {k} (r : Routine ((k+1)+3)) (d : ℕ) :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),∀ (word : List Symbol) (N W u : ℕ) (out : Store (k+1)),
      2≤N → word.length≤N → Symbol.blank∉word → u≤N^d*2^W →
      r.Returns (N^d) (ListRegisterProgram.wordStore (initialBanks k word)) u (ListRegisterProgram.wordStore out) →
      ∃ t≤N^D*2^W,HaltsUsing M word (fun bits=>bits=out 0) t (N^D) := by
  let X := Bound.size
  let P := Bracket.powerOf X d
  let header := Bound.add (.mul (.const 3) (.mul X (.add X (.const 1))))
    (.add (.mul (.const 8) X) (.const (3*(k+3)+8)))
  let whole := Bound.add header (.add (.mul (.const 8) (.mul (.add P (.const 1)) P))
    (.add (.mul (.const 2) X) (.add P (.const 3))))
  obtain ⟨D,ceil⟩ := whole.power
  refine ⟨_,compile r.code r.entry,D,?_⟩
  intro word N W u out large len clean ticks path
  obtain ⟨last,stop,tr⟩ := path
  rw [rawStore] at tr
  obtain ⟨t,time_,halt⟩ := ssc_tm_stack_execute r.code r.entry last word (ListRegisterProgram.wordStore out) clean stop tr
  have cap := ceil N large
  simp only [whole,header,P,X,Bound.eval,Bracket.powerOfEval] at cap
  let base := 3*N*(N+1)+8*N+3*(k+3)+8
  have h : 3*word.length*(word.length+1)+8*word.length+3*(k+3)+8≤base := by dsimp [base]; gcongr
  have bound : base+8*(N^d+1)*N^d≤N^D := by
    dsimp [base]; simp only [Nat.mul_assoc] at cap ⊢; omega
  have overhead : base≤base*2^W := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left base (Nat.one_le_two_pow (n:=W))
  have time : t≤N^D*2^W := calc
    _ ≤ _ := time_
    _ ≤ base*2^W+8*(N^d+1)*(N^d*2^W) := Nat.add_le_add (h.trans overhead) (Nat.mul_le_mul_left _ ticks)
    _ = (base+8*(N^d+1)*N^d)*2^W := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ bound
  have zero : ListRegisterProgram.wordStore out 0=out 0 := ListRegisterProgram.wordStore_port _ 0
  rw [zero] at halt
  obtain ⟨cfg,pos,lo,hi,bits,trace,stop,report,ans,low,high,space,visited⟩ := halt
  refine ⟨t,time,cfg,pos,lo,hi,bits,trace,stop,report,ans,low,high,space.trans ?_,visited⟩
  omega
