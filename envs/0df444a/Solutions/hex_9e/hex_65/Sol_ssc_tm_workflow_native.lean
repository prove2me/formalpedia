-- Prove2me | solution 1 for ssc_tm_workflow_native
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:00.187394+00:00
-- url     : https://prove2.me/submissions/672a89dc-c410-42a1-905d-b1500ebe9491

import Definitions.hex_1f.hex_a4.Def_SscWorkflowRoutines
import Theorems.hex_e7.hex_bc.Thm_ssc_tm_stack_subcall

open Ssc Ssc.WordCode Ssc.StackCode Ssc.StackCode.Workflow OAI.Algorithms.SubexponentialSAT

/-- A native call and a compiled word routine have identical register boundaries. The
caller retains all logical registers except the query register, which receives the answer. -/
theorem solution {v q B t S : ℕ} (ports : NativeStack.Ports v) (M : Machine q)
    (s : Store v) (input : List Symbol) (test : List Bool→Prop)
    (left : s ports.left=[]) (right : s ports.right=NativeStack.bodyBits input)
    (path : HaltsUsing M input test t S) (room : (pack (ListRegisterProgram.wordStore s)).length+8*S+10≤B) :
    ∃ bits, test bits ∧ ∃ u≤4*t+7*S+10,
      (native ports M).Returns B (ListRegisterProgram.wordStore s) u
        (ListRegisterProgram.wordStore (Function.update s ports.right bits)) := by
  let bank := ListRegisterProgram.wordStore s
  obtain ⟨bits,ok,u,time,path'⟩ := ssc_tm_stack_subcall (logicalPorts ports) M bank input test t S path
  have l : Function.update s ports.left []=s := by rw [←left,Function.update_eq_self]
  have r : Function.update s ports.right (NativeStack.bodyBits input)=s := by rw [←right,Function.update_eq_self]
  dsimp only [bank] at path'
  rw [frameWord,frameWord,l,r] at path'
  exact ⟨bits,ok,u,time,.done,rfl,NativeStack.widenRun path' room⟩
