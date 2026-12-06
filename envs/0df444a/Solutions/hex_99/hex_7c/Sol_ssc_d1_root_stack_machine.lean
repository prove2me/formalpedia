-- Prove2me | solution 1 for ssc_d1_root_stack_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:02.124498+00:00
-- url     : https://prove2.me/submissions/95e942a9-881a-48a9-8599-a40294376878

import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Theorems.hex_57.hex_5c.Thm_ssc_tm_bounded_workflow

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

private theorem rawInput (k : ℕ) (word : List Symbol) :
    SharedRegisters.bank (k+1) (![word.flatMap symbolBits,[],[]]:Store 3)=initialBanks k word := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [SharedRegisters.small _ _ (by decide : 0<3)]; rfl
  · change SharedRegisters.bank (k+1) _ j.succ=[]
    by_cases h : j.succ.val<3
    · rw [SharedRegisters.small _ _ h]
      have t : j.val=0 ∨ j.val=1 := by change j.val+1<3 at h; omega
      rcases t with h|h <;> simp [Fin.val_succ,h]
    · exact SharedRegisters.blank _ _ (Nat.le_of_not_gt h)

private theorem compileRoot {n : ℕ} (P : Ssc.StackCode.Workflow.Routine (n+3)) (d : ℕ) (nz : 0<n) :
    ∃q,∃M : Machine q,∃D,∀ (word : List Symbol) (N W u : ℕ) (ans : List Bool),2≤N → word.length≤N → Symbol.blank∉word →
    u≤N^d*2^W → P.Returns (N^d) (ListRegisterProgram.wordStore (SharedRegisters.bank n ![word.flatMap symbolBits,[],[]])) u
      (ListRegisterProgram.wordStore (SharedRegisters.bank n ![ans,[],[]])) →
    ∃t≤N^D*2^W,HaltsUsing M word (fun bits=>bits=ans) t (N^D) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨q,M,D,compile⟩ := ssc_tm_bounded_workflow P d
    refine ⟨q,M,D,?_⟩
    intro word N W u ans big len clean price tr
    rw [rawInput] at tr
    obtain ⟨t,cost,halt⟩ := compile word N W u _ big len clean price tr
    have zero : SharedRegisters.bank (k+1) (![ans,[],[]]:Store 3) 0=ans := by
      rw [SharedRegisters.small _ _ (by decide : 0<3)]; rfl
    exact ⟨t,cost,zero ▸ halt⟩

set_option maxRecDepth 8000
attribute [local irreducible] RecursiveDriver.ordinary LeafBridge.work RootAdapters.params RootAdapters.first RootAdapters.final_

theorem solution (C switch e d : ℕ) (alu : BinaryMagnitude.Sound) {q} (evalM : Machine q) :
    ∃q',∃M : Machine q',∃D,∀(I : Input) (W u : ℕ) (last : List Bool),
    let word := encode I
    let raw := word.flatMap symbolBits
    let N := I.s+word.length+2
    let B := N^e
    let ctx := RootAdapters.context C switch raw
    let start := RootAdapters.boot raw
    2≤B → raw.length≤B → ctx.length≤B → start.length≤B → last.length≤B → u≤B^d*2^W →
    (RecursiveDriver.machine alu evalM).Returns (B^d)
      (ListRegisterProgram.wordStore (SharedRegisters.bank (RecursiveDriver.width alu) ![ctx,start,[false]])) u
      (ListRegisterProgram.wordStore (SharedRegisters.bank (RecursiveDriver.width alu) ![ctx,last,[]])) →
    ∃t≤N^D*2^W,HaltsUsing M word (fun bits=>bits=RootControl.output ctx last) t (N^D) := by
  obtain ⟨a,wrap⟩ := RootWorkflow.run C switch alu evalM d
  have pos : 0<RootWorkflow.width C switch alu := (by decide : 0<3).trans_le
    ((RecursiveDriver.wide alu).trans (le_max_right (RootWorkflow.localWidth C switch) _))
  obtain ⟨q',M,D,end_⟩ := compileRoot (RootWorkflow.routine C switch alu evalM) (e*a) pos
  refine ⟨q',M,D,?_⟩
  intro I W u last word raw N B ctx start large rawFit c s f price visit
  obtain ⟨t,time_,trace⟩ := wrap B W u raw last large rawFit c s f price visit
  have powers : B^a=N^(e*a) := (pow_mul _ _ _).symm
  rw [powers] at time_ trace
  exact end_ word N W t _ (by dsimp [N]; omega) (by dsimp [N]; omega) (QueryLayout.cleanNetwork I) time_ trace
