-- Prove2me | solution 1 for ssc_tm_assignment_fold
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:43.495021+00:00
-- url     : https://prove2.me/submissions/ceafb650-a47e-4594-8e6a-26c4d9cfb4f5

import Definitions.hex_b7.hex_78.Def_SscWordVisit
import Definitions.hex_91.hex_29.Def_SscVisitMachine
import Theorems.hex_bc.hex_55.Thm_ssc_tm_workflow

open Ssc Ssc.StackCode Ssc.StackCode.Workflow Ssc.WordCode Ssc.WordCode.Resources
open OAI.Algorithms.SubexponentialSAT

private theorem costPower {v} (b : Block v) (p : Poly b) : ∃ d : ℕ,
    ∀ B s, 2≤B → Fits s B → b.proc.bound s≤B^d := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨d,hd⟩ := f.power
  exact ⟨d,fun B s h fit=>(hf B s h fit).1.trans (hd B h)⟩

/-- A single physical TM processes all assignments, performs the callback on each, and
returns the final processed register. Only the runtime contains the number of assignments. -/
theorem solution {k : ℕ} (e : WordVisit.Slots (k+1)) (init body finish : Block (k+1))
    (initPoly : Poly init) (bodyPoly : Poly body) (finishPoly : Poly finish)
    (bounded : Stable body) (keep : ∀ s,body.proc.result s (e 0)=s (e 0)) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ), ∀ (w : List Symbol) (B width : ℕ),
      let s := initialBanks k w
      let a := init.proc.result s
      let visit := WordVisit.round e body
      let out := WordVisit.states visit a (2^width)
      let H := B^d
      let peak := (k+4)*(B+1)+H+1
      Symbol.blank∉w → 2≤B → Fits s B → Fits a B →
      (a (e 0)).length=width → bitsValue (a (e 0))=0 →
      ∃ t≤3*w.length*(w.length+1)+8*w.length+3*(k+3)+8+
        8*(peak+1)*((H+2)*(2^width+2)),
        HaltsUsing M w (fun bits=>bits=finish.proc.result out 0) t (2*w.length+peak+3) := by
  let p := WordVisit.round e body
  obtain ⟨a,ha⟩ := costPower init initPoly
  obtain ⟨b,hb⟩ := costPower p (WordVisit.polynomial e bodyPoly)
  obtain ⟨c,hc⟩ := costPower finish finishPoly
  let d := a+b+c
  let parts := VisitMachine.parts init.proc p.proc finish.proc
  let route := VisitMachine.route (e 3)
  obtain ⟨q,M,physical⟩ := ssc_tm_workflow (k:=k+3) parts route VisitMachine.Phase.start
  refine ⟨q,M,d,?_⟩
  intro w B width
  dsimp only
  intro clean size inputs start len zero
  let s := initialBanks k w
  let i := init.proc.result s
  let out := WordVisit.states p i (2^width)
  let H := B^d
  let peak := (k+4)*(B+1)+H+1
  have costs (j : ℕ) (hj : j≤d) : B^j≤H := Nat.pow_le_pow_right (by omega) hj
  have si : init.proc.bound s≤H := (ha B s size inputs).trans (costs a (by dsimp [d]; omega))
  have fit : ∀ j,Fits (WordVisit.states p i j) B := WordVisit.sizes p (WordVisit.stable e bounded) size start
  have sv (j) : p.proc.bound (WordVisit.states p i j)≤H :=
    (hb B _ size (fit j)).trans (costs b (by dsimp [d]; omega))
  have sf : finish.proc.bound out≤H := (hc B out size (fit _)).trans (costs c (by dsimp [d]; omega))
  have cert := WordVisit.schedule e body i keep zero len (B:=B) (H:=H) (fun j _=>fit j) (fun j _=>sv j)
  obtain ⟨T,hT,trace⟩ := VisitMachine.execute init.proc p.proc finish.proc (e 3) s inputs si cert (fit _) sf
  rw [rawStore] at trace
  obtain ⟨t,budget,run⟩ := physical w peak T (ListRegisterProgram.wordStore (finish.proc.result out)) clean trace
  have output : ListRegisterProgram.wordStore (finish.proc.result out) 0=finish.proc.result out 0 :=
    ListRegisterProgram.wordStore_port _ 0
  refine ⟨t,budget.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hT) _),?_⟩
  simpa only [output] using run
