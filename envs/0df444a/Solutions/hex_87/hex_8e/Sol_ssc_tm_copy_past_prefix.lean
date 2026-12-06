-- Prove2me | solution 1 for ssc_tm_copy_past_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:47.679474+00:00
-- url     : https://prove2.me/submissions/7b5c78e4-20c3-48c9-aa23-2f0a0ea6a629

import Theorems.hex_f6.hex_92.Thm_ssc_tm_copy_round
namespace SpacedCopyProof
open Ssc

private theorem appendRun {lo hi : ℤ} {x y z : Cfg 35 × ℤ} {t u : ℕ}
    (first : Segment copyMachine lo hi x t y) (second : Segment copyMachine lo hi y u z) :
    Segment copyMachine lo hi x (t+u) z := by
  induction first with
  | stop _ _ => simpa using second
  | cons bounds action _ ih => simpa [Nat.succ_add] using Segment.cons bounds action (ih second)

private theorem finalMove (L R : List Symbol) (p : ℤ) :
    advance copyMachine (copyCfg 0 .blank L (.blank::R) p)=some (copyCfg 8 .blank (.blank::L) R (p+1)) := by
  have act : copyMachine (copyLabel 0 .blank) .blank=some (copyLabel 8 .blank,.move .right) := by
    simp [copyMachine,copyLabel,copyAction,symbolIndex]
  simp [advance,Turing.TM0.step,displacement,copyCfg,show (Turing.Tape.mk₂ L (.blank::R)).head=.blank from rfl,act]
  rfl

private theorem loop (n : ℕ) (pad : List Symbol) (clean : Symbol.blank∉pad) (base : ℤ) (L R rest front : List Symbol) (size : front.length+rest.length=n)
    (nonblank : Symbol.blank∉rest) (old : Symbol.blank∉front) :
    Segment copyMachine base (base+2*n+pad.length+1)
      (copyCfg 0 .blank (front.reverse++L) (rest++ .blank::pad++front++List.replicate rest.length .blank++R) (base+front.length))
      (rest.length*(2*(n+pad.length)+6)+1)
      (copyCfg 8 .blank (.blank::(front++rest).reverse++L) (pad++(front++rest)++R) (base+n+1)) := by
  induction rest generalizing front with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    subst n
    let p := base+front.length
    let h := finalMove (front.reverse++L) (pad++front++R) p
    have run := Segment.cons (M:=copyMachine) (lo:=base) (hi:=base+2*(front.length:ℤ)+pad.length+1)
      (show base≤p ∧ p≤base+2*(front.length:ℤ)+pad.length+1 by dsimp [p]; omega) h
      (Segment.stop _ (show base≤p+1 ∧ p+1≤base+2*(front.length:ℤ)+pad.length+1 by dsimp [p]; omega))
    simpa [p,List.append_assoc] using run
  | cons x rest ih =>
    let pos := base+front.length
    let P := front++[x]
    let after := List.replicate rest.length Symbol.blank++R
    have hx : x≠.blank := by intro eq; apply nonblank; simp [eq]
    have remain : Symbol.blank∉rest := fun hit => nonblank (List.mem_cons_of_mem _ hit)
    have pc : Symbol.blank∉P := by simp [P,old,hx.symm]
    have size' : P.length+rest.length=n := by simp [P] at *; omega
    have corridor : (rest++ .blank::(pad++front)).length=n+pad.length := by simp at *; omega
    have high : pos+1+rest.length+1+(pad++front).length≤base+2*n+pad.length+1 := by dsimp [pos]; simp at size ⊢; omega
    have q := ssc_tm_copy_round x rest (pad++front) (front.reverse++L) after pos base (base+2*n+pad.length+1) hx remain (by simp [clean,old]) (by dsimp [pos]; omega) high
    dsimp only at q
    rw [corridor] at q
    have advancePos : pos+1=base+P.length := by simp [pos,P]; omega
    have step : Segment copyMachine base (base+2*n+pad.length+1)
        (copyCfg 0 .blank (front.reverse++L) ((x::rest)++ .blank::pad++front++List.replicate (x::rest).length .blank++R) pos)
        (2*(n+pad.length)+6)
        (copyCfg 0 .blank (P.reverse++L) (rest++ .blank::pad++P++List.replicate rest.length .blank++R) (base+P.length)) := by
      rw [advancePos] at q
      simpa [P,after,List.append_assoc,List.replicate_succ,List.reverse_append] using q
    have tail := ih P size' remain pc
    have run := appendRun step tail
    have merged : P++rest=front++x::rest := by simp [P,List.append_assoc]
    have time : 2*(n+pad.length)+6+(rest.length*(2*(n+pad.length)+6)+1)=(x::rest).length*(2*(n+pad.length)+6)+1 := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    rw [time,merged] at run
    exact run

end SpacedCopyProof

theorem solution (word pad left right : List Ssc.Symbol) (base : ℤ)
    (nonblank : Ssc.Symbol.blank∉word) (clean : Ssc.Symbol.blank∉pad) :
    let n := word.length
    let h := pad.length
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse++left) (pad++word++right) (base+n+1)
    Ssc.Segment Ssc.copyMachine base (base+2*n+h+1)
      (Ssc.copyCfg 0 .blank left (word++ .blank::pad++List.replicate n .blank++right) base)
      (n*(2*(n+h)+6)+1) done ∧ Turing.TM0.step Ssc.copyMachine done.1=none := by
  refine ⟨?_,?_⟩
  · simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,Nat.cast_zero,add_zero] using
      SpacedCopyProof.loop word.length pad clean base left right word [] (by simp) nonblank (by simp)
  · simp [Ssc.copyCfg,Turing.TM0.step,Ssc.copyMachine,Ssc.copyLabel,Ssc.copyAction]
