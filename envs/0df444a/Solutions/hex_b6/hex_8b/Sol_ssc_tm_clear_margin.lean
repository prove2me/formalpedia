-- Prove2me | solution 1 for ssc_tm_clear_margin
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.621986+00:00
-- url     : https://prove2.me/submissions/32d6cba9-35d5-41ab-85cb-61dc63e5c735

import Definitions.hex_ba.hex_24.Def_SscCallFrame
namespace EraseSpacerProof
open Ssc

private theorem steps (xs left : List Symbol) (pos : ℤ) :
    advance clearZeros (clearCfg 0 left (.zero::xs) pos)=some (clearCfg 1 left (.blank::xs) pos) ∧
    advance clearZeros (clearCfg 1 left (.blank::xs) pos)=some (clearCfg 0 (.blank::left) xs (pos+1)) := by
  constructor <;> simp [advance,Turing.TM0.step,displacement,clearCfg,clearZeros,
    show (Turing.Tape.mk₂ left (.zero::xs)).head=.zero from rfl]
  all_goals rfl

private theorem noStep (left right : List Symbol) (pos : ℤ) (stop : right.headD .blank≠Symbol.zero) :
    Turing.TM0.step clearZeros (clearCfg 0 left right pos).1=none := by
  have head : (Turing.Tape.mk₂ left right).head=right.headD .blank := by cases right <;> rfl
  have different : (Turing.Tape.mk₂ left right).head≠Symbol.zero := head ▸ stop
  have action : clearZeros 0 (Turing.Tape.mk₂ left right).head=none := by simp [clearZeros,different]
  simp only [Turing.TM0.step,clearCfg,action,Option.map_none]

end EraseSpacerProof

theorem solution (b : ℕ) (left right : List Ssc.Symbol) (pos lo hi : ℤ)
    (start : lo≤pos) (space : pos+b≤hi) (stop : right.headD .blank≠Ssc.Symbol.zero) :
    let finish := Ssc.clearCfg 0 (List.replicate b .blank++left) right (pos+b)
    Ssc.Segment Ssc.clearZeros lo hi (Ssc.clearCfg 0 left (List.replicate b .zero++right) pos) (2*b) finish ∧
      Turing.TM0.step Ssc.clearZeros finish.1=none := by
  refine ⟨?_,EraseSpacerProof.noStep _ _ _ stop⟩
  induction b generalizing pos left with
  | zero =>
    simpa only [List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.cast_zero,add_zero] using
      Ssc.Segment.stop (M:=Ssc.clearZeros) (Ssc.clearCfg 0 left right pos) (show lo≤pos ∧ pos≤hi by omega)
  | succ b ih =>
    let tail := List.replicate b Ssc.Symbol.zero++right
    have ⟨write,move⟩ := EraseSpacerProof.steps tail left pos
    have inside : lo≤pos ∧ pos≤hi := by omega
    have remain := ih (.blank::left) (pos+1) (by omega) (by omega)
    have append : List.replicate b Ssc.Symbol.blank++ .blank::left = List.replicate (b+1) Ssc.Symbol.blank++left := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    have shift : pos+1+b=pos+(b+1:ℕ) := by omega
    have run := Ssc.Segment.cons inside write (Ssc.Segment.cons inside move remain)
    rw [append,shift] at run
    simpa only [tail,List.replicate_succ,List.cons_append,Nat.mul_succ,show (2:ℕ)=1+1 from rfl,Nat.add_assoc] using run
