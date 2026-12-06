-- Prove2me | solution 1 for ssc_tm_tape_task
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:26.376996+00:00
-- url     : https://prove2.me/submissions/146fbcb9-8111-46a6-adac-632142697e62

import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord
import Theorems.hex_57.hex_5c.Thm_ssc_tm_bounded_workflow

open Ssc Ssc.WordCode Ssc.TapeTask Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

private theorem external (k : ℕ) (w : List Symbol) :
    SharedRegisters.bank (k+1) (threeWords (w.flatMap symbolBits) [] [])=initialBanks k w := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [SharedRegisters.small _ _ (by decide : 0<3)]; rfl
  · change SharedRegisters.bank (k+1) _ j.succ=[]
    by_cases h : j.succ.val<3
    · rw [SharedRegisters.small _ _ h]
      have few : j.val=0 ∨ j.val=1 := by change j.val+1<3 at h; omega
      rcases few with h|h <;> simp [threeWords,Fin.val_succ,h]
    · exact SharedRegisters.blank _ _ (Nat.le_of_not_gt h)

theorem solution (P : TapeTask.Program) (d : ℕ) :
    ∃q,∃M : Machine q,∃D,∀ (w : List Symbol) (B k : ℕ) (out : List Bool),2≤B → w.length≤B →
    Symbol.blank∉w → Executes P d B (2^k) (threeWords (w.flatMap symbolBits) [] []) (threeWords out [] []) →
    ∃t≤B^D*2^k,HaltsUsing M w (fun bits=>bits=out) t (B^D) := by
  obtain ⟨width,wide,code⟩ := P
  cases width with
  | zero => omega
  | succ j =>
    obtain ⟨q,M,D,compile⟩ := ssc_tm_bounded_workflow code d
    refine ⟨q,M,D,?_⟩
    intro w B k out big len clean h
    obtain ⟨u,paid,trace⟩ := h
    change code.Returns (B^d) (ListRegisterProgram.wordStore (SharedRegisters.bank (j+1) (threeWords (w.flatMap symbolBits) [] []))) u
      (ListRegisterProgram.wordStore (SharedRegisters.bank (j+1) (threeWords out [] []))) at trace
    rw [external] at trace
    have first : SharedRegisters.bank (j+1) (threeWords out [] []) 0=out := by
      rw [SharedRegisters.small _ _ (by decide : 0<3)]; rfl
    obtain ⟨t,clock,halt⟩ := compile w B k u _ big len clean (by omega) trace
    exact ⟨t,clock,first ▸ halt⟩
