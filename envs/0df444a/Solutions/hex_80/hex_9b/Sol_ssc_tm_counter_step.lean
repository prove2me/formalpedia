-- Prove2me | solution 1 for ssc_tm_counter_step
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:16.813587+00:00
-- url     : https://prove2.me/submissions/6f428b4e-d326-4ea5-900c-9c9449d22e54

import Definitions.hex_9b.hex_b7.Def_SscCounter
private theorem head₂ (L R : List Ssc.Symbol) (x : Ssc.Symbol) :
    (Turing.Tape.mk₂ L (x::R)).head=x := rfl

private theorem right₂ (L R : List Ssc.Symbol) (x : Ssc.Symbol) :
    (Turing.Tape.mk₂ L (x::R)).move .right = Turing.Tape.mk₂ (x::L) R := rfl

private theorem left₂ (L R : List Ssc.Symbol) (x : Ssc.Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left = Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,
    Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]

private theorem write₂ (L R : List Ssc.Symbol) (x y : Ssc.Symbol) :
    (Turing.Tape.mk₂ L (x::R)).write y = Turing.Tape.mk₂ L (y::R) := rfl

private theorem appendRun {lo hi : ℤ} {x y z : Ssc.Cfg 4 × ℤ} {t u : ℕ}
    (a : Ssc.Segment Ssc.assignmentCounter lo hi x t y)
    (b : Ssc.Segment Ssc.assignmentCounter lo hi y u z) :
    Ssc.Segment Ssc.assignmentCounter lo hi x (t+u) z := by
  induction a with
  | stop => simpa using b
  | cons bounds step _ ih => simpa [Nat.succ_add] using Ssc.Segment.cons bounds step (ih b)

private theorem consRep (x : Ssc.Symbol) (k : ℕ) (xs : List Ssc.Symbol) :
    x :: (List.replicate k x ++ xs) = List.replicate k x ++ x::xs := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih

private theorem carry (k : ℕ) (L R : List Ssc.Symbol) (p lo hi : ℤ) (lower : lo ≤ p) (upper : p+k ≤ hi) :
    Ssc.Segment Ssc.assignmentCounter lo hi
      (Ssc.counterCfg 2 L (List.replicate k .one++R) p) (2*k)
      (Ssc.counterCfg 2 (List.replicate k .zero++L) R (p+k)) := by
  induction k generalizing L p with
  | zero =>
    simpa using (Ssc.Segment.stop (M:=Ssc.assignmentCounter) (Ssc.counterCfg 2 L R p)
      (show lo ≤ p ∧ p ≤ hi from ⟨lower,by omega⟩))
  | succ k ih =>
    have bounds : lo ≤ p ∧ p ≤ hi := ⟨lower,by omega⟩
    let rest := List.replicate k Ssc.Symbol.one ++ R
    have write : Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 2 L (.one::rest) p) =
        some (Ssc.counterCfg 3 L (.zero::rest) p) := by
      simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,head₂,write₂]
    have move : Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 3 L (.zero::rest) p) =
        some (Ssc.counterCfg 2 (.zero::L) rest (p+1)) := by
      simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,right₂]
    have next := ih (.zero::L) (p+1) (by omega) (by omega)
    have run := Ssc.Segment.cons bounds write (Ssc.Segment.cons bounds move next)
    rw [show 2*k+1+1=2*(k+1) by omega] at run
    simpa [rest,Nat.mul_succ,List.replicate_succ',List.append_assoc,add_assoc,add_left_comm,add_comm,consRep]
      using run

private theorem rewind (k : ℕ) (R : List Ssc.Symbol) (x : Ssc.Symbol) (bit : x ≠ .sep) (hi : ℤ)
    (upper : (k:ℤ)+1 ≤ hi) :
    Ssc.Segment Ssc.assignmentCounter 0 hi
      (Ssc.counterCfg 4 (List.replicate k .zero++[.sep]) (x::R) (k+1)) (k+2)
      (Ssc.counterCfg 1 [.sep] (List.replicate k .zero++(x::R)) 1) := by
  induction k generalizing x R with
  | zero =>
    have move : Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 4 [.sep] (x::R) 1) =
        some (Ssc.counterCfg 4 [] (.sep::x::R) 0) := by
      simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,head₂,left₂,bit]
    have again : Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 4 [] (.sep::x::R) 0) =
        some (Ssc.counterCfg 1 [.sep] (x::R) 1) := by
      simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,head₂,right₂]
    simpa using Ssc.Segment.cons (show (0:ℤ) ≤ 1 ∧ 1 ≤ hi from ⟨by decide,by omega⟩) move
      (Ssc.Segment.cons (show (0:ℤ) ≤ 0 ∧ 0 ≤ hi from ⟨by decide,by omega⟩) again
      (Ssc.Segment.stop _ (show (0:ℤ) ≤ 1 ∧ 1 ≤ hi from ⟨by decide,by omega⟩)))
  | succ k ih =>
    let L := List.replicate k Ssc.Symbol.zero ++ [.sep]
    have move : Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 4 (.zero::L) (x::R) (k+1+1)) =
        some (Ssc.counterCfg 4 L (.zero::x::R) (k+1)) := by
      simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,head₂,left₂,bit]
    have tail := ih (x::R) .zero (by decide) (by omega)
    have first := Ssc.Segment.cons (show (0:ℤ) ≤ k+1+1 ∧ (k:ℤ)+1+1 ≤ hi from ⟨by omega,by omega⟩) move tail
    simpa [L,List.replicate_succ',List.append_assoc,add_assoc,consRep] using first
private theorem mark (R : List Ssc.Symbol) :
    Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 1 [.sep] R 1) =
      some (Ssc.counterCfg 2 [.sep] R 1) := by
  simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,Turing.Tape.write_self]

theorem solution (k : ℕ) :
    (∀ tail : List Bool, let n := k+1+tail.length
      Ssc.Segment Ssc.assignmentCounter 0 (n+1)
        (Ssc.counterVisit (List.replicate k true ++ false::tail)) (3*k+4)
        (Ssc.counterVisit (List.replicate k false ++ true::tail))) ∧
    let last := Ssc.counterCfg 2 (List.replicate k .zero++[.sep]) [.sep] (k+1)
    Ssc.Segment Ssc.assignmentCounter 0 (k+1) (Ssc.counterVisit (List.replicate k true))
      (2*k+1) last ∧ Turing.TM0.step Ssc.assignmentCounter last.1 = none := by
  constructor
  · intro tail
    let R := tail.map Ssc.bit ++ [.sep]
    let hi : ℤ := k+1+tail.length+1
    let zeros := List.replicate k Ssc.Symbol.zero ++ [.sep]
    have ret := rewind k R .one (by decide) hi (by dsimp [hi]; omega)
    have flip : Ssc.advance Ssc.assignmentCounter (Ssc.counterCfg 2 zeros (.zero::R) (k+1)) =
        some (Ssc.counterCfg 4 zeros (.one::R) (k+1)) := by
      simp [Ssc.advance,Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Ssc.counterCfg,head₂,write₂]
    have suffix := Ssc.Segment.cons (show (0:ℤ) ≤ k+1 ∧ (k:ℤ)+1 ≤ hi from ⟨by omega,by dsimp [hi]; omega⟩)
      flip ret
    have clear := carry k [.sep] (.zero::R) 1 0 hi (by decide) (by dsimp [hi]; omega)
    rw [add_comm (1:ℤ) (k:ℤ)] at clear
    have run := appendRun clear suffix
    have full := Ssc.Segment.cons (show (0:ℤ) ≤ 1 ∧ 1 ≤ hi from ⟨by decide,by dsimp [hi]; omega⟩)
      (mark _) run
    have time : 2*k+(k+2+1)+1=3*k+4 := by omega
    simpa [Ssc.counterVisit,Ssc.bit,hi,R,zeros,time,List.append_assoc] using full
  · have clear := carry k [.sep] [.sep] 1 0 ((k:ℤ)+1) (by decide) (by omega)
    rw [add_comm (1:ℤ) (k:ℤ)] at clear
    have run := Ssc.Segment.cons (show (0:ℤ) ≤ 1 ∧ 1 ≤ (k:ℤ)+1 from ⟨by decide,by omega⟩) (mark _) clear
    refine ⟨by simpa [Ssc.counterVisit,Ssc.bit] using run,?_⟩
    simp [Ssc.counterCfg,Turing.TM0.step,Ssc.assignmentCounter,head₂]
