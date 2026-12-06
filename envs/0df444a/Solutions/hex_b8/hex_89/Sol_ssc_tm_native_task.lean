-- Prove2me | solution 1 for ssc_tm_native_task
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:54.981588+00:00
-- url     : https://prove2.me/submissions/e0c7f7d7-d131-4590-9e5c-af0d18709203

import Definitions.hex_6d.hex_9d.Def_SscNativeTask
import Theorems.hex_9e.hex_65.Thm_ssc_tm_workflow_native

open Ssc Ssc.D1 Ssc.TapeTask Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

theorem solution {q : ℕ} (M : Machine q) (d : ℕ) : ∃e,∀ {B fee t S : ℕ}
    (ctx : List Bool) (w : List Symbol) (pred : List Bool→Prop),2≤B → 0<fee →
    ctx.length≤B → (NativeStack.bodyBits w).length≤B → HaltsUsing M w pred t S → t≤B^d*fee → S≤B^d →
    ∃a,pred a ∧ Executes (NativeTask.program M) e B fee (threeWords ctx (NativeStack.bodyBits w) []) (threeWords ctx a []) := by
  let N := Bound.size
  let plan := Bound.add (.mul (.const 6) (.add N (.const 1))) (.add (.mul (.const 16) (Workflow.Bracket.powerOf N d)) (.const 21))
  obtain ⟨e,space⟩ := plan.power
  refine ⟨e,?_⟩
  intro B fee t S ctx w pred big yes ctxSize inSize halted timed tape
  let s := threeWords ctx (NativeStack.bodyBits w) []
  have size := packedSize s (D1.RecursiveDriver.fit3 ctxSize inSize (Nat.zero_le _))
  have max_ : 6*(B+1)+(16*B^d+21)≤B^e := by
    simpa only [plan,N,Bound.eval,Workflow.Bracket.powerOfEval] using space B big
  have room : (pack (ListRegisterProgram.wordStore s)).length+8*S+10≤B^e := by
    change (pack (ListRegisterProgram.wordStore s)).length≤6*(B+1) at size
    omega
  obtain ⟨out,ok,u,paid,trace⟩ := ssc_tm_workflow_native NativeTask.ports M s w pred rfl rfl halted room
  have saved : Function.update s NativeTask.ports.right out=threeWords ctx out [] := by
    funext i; fin_cases i <;> rfl
  have bank3 (st : State) : SharedRegisters.bank 3 st=st := by
    funext i; apply SharedRegisters.small _ _ i.isLt
  rw [saved] at trace
  have count : u+1≤B^e*fee := by
    have a := Nat.mul_le_mul_right fee (show 4*B^d+(7*B^d+11)≤B^e by omega)
    have h := Nat.le_mul_of_pos_right (7*B^d+11) yes
    rw [Nat.add_mul,Nat.mul_assoc 4] at a
    omega
  refine ⟨out,ok,u,count,?_⟩
  change (Workflow.native NativeTask.ports M).Returns _ (ListRegisterProgram.wordStore (SharedRegisters.bank 3 s)) _
    (ListRegisterProgram.wordStore (SharedRegisters.bank 3 (threeWords ctx out [])))
  simpa only [bank3] using trace
