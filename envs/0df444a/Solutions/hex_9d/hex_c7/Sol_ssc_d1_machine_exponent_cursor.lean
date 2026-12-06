-- Prove2me | solution 1 for ssc_d1_machine_exponent_cursor
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:54.324961+00:00
-- url     : https://prove2.me/submissions/e4e2306a-8b48-44c8-80d7-7e67e83fd858

import Definitions.hex_17.hex_70.Def_SscModeCursorBudget
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function
import Theorems.hex_f9.hex_9b.Thm_ssc_d1_mode_prefixes

open Ssc Ssc.D1 Ssc.D1.ModeCursor Ssc.D1.ModeCursorTape

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧
      (∀ stack : List ModeCursor.Task,let word := (frontier stack).map Ssc.bit
        ∃t≤(word.length+2)^D,HaltsUsing M word (fun out=>out=result (step stack).1 (step stack).2) t ((word.length+2)^D)) ∧
      ∀ (tiers : List ℕ) (b : ℕ),let root := [initial tiers b]
        outputs (prefixCount tiers b) root=exponentLists tiers b ∧
        after (prefixCount tiers b) root=[] ∧
        prefixCount tiers b≤(tiers.length+1)*(exponentLists tiers b).length ∧
        ∀i,(frontier (after i root)).length≤allowance tiers.length tiers.sum b := by
  obtain ⟨q,M,D,pos,eval⟩ := ssc_tm_binary_function (f:=advance) (moveWord (WordCode.WordFunction.argument (0:Fin 1)))
  refine ⟨q,M,D,pos,?_,?_⟩
  · intro stack
    have run := eval (frontier stack)
    rw [correct] at run
    exact run
  · intro js b
    have h : work [initial js b]=prefixCount js b := by simp [work,initial]
    exact ⟨ModeCursor.stream js b,(allOutputs _ _ h).2,ssc_d1_mode_prefixes js b,fun i=>fitsTape _ (reachable js b i)⟩
