-- Prove2me | solution 1 for ssc_tm_copy_input
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:24.828763+00:00
-- url     : https://prove2.me/submissions/16ddaeb3-4fb8-4d68-9c83-8fd7274d9af3

import Theorems.hex_1e.hex_09.Thm_ssc_tm_copy_word
import Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment


theorem solution (word : List Ssc.Symbol) (nonblank : Ssc.Symbol.blank∉word) :
    let n := word.length
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse) word (n+1)
    let time := n*(2*n+6)+1
    Ssc.after Ssc.copyMachine word time=some done ∧ Turing.TM0.step Ssc.copyMachine done.1=none ∧
      ∀ j ≤ time, ∀ c pos, Ssc.after Ssc.copyMachine word j=some (c,pos) → 0≤pos ∧ pos≤2*n+1 := by
  let n := word.length
  let cap := 2*(n:ℤ)+1
  let done := Ssc.copyCfg 8 .blank (.blank::word.reverse) word ((n:ℤ)+1)
  let start := Ssc.copyCfg 0 .blank [] (word++ .blank::List.replicate n .blank) 0
  have pad : Turing.ListBlank.mk word=Turing.ListBlank.mk (word++ .blank::List.replicate n .blank) := by
    apply Quotient.sound'
    exact Or.inl ⟨n+1,by simp only [List.replicate_succ]; rfl⟩
  have tape := congrArg (Turing.Tape.mk' (Turing.ListBlank.mk ([]:List Ssc.Symbol))) pad
  have initial : Ssc.after Ssc.copyMachine word 0=some start := by
    change some ((⟨0,Turing.Tape.mk₂ [] word⟩ : Ssc.Cfg 35), (0:ℤ))=_
    unfold start Ssc.copyCfg
    rw [show Turing.Tape.mk₂ [] word=Turing.Tape.mk₂ [] (word++ .blank::List.replicate n .blank) from tape]
    rfl
  obtain ⟨seg,halt⟩ := ssc_tm_copy_word word [] [] 0 nonblank
  have run : Ssc.Segment Ssc.copyMachine 0 cap start (n*(2*n+6)+1) done := by
    simpa [start,done,cap,n,List.cons_append] using seg
  have after := ssc_tm_segment word initial run
  refine ⟨by simpa only [zero_add] using after.1,by simpa [done,n] using halt,?_⟩
  intro j hj c pos visit
  exact after.2 j hj (c,pos) (by simpa only [zero_add] using visit)
