-- Prove2me | solution 1 for ssc_tm_counter_enumeration
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:49.553192+00:00
-- url     : https://prove2.me/submissions/a52f70f0-e383-4f1f-af2d-fdea2780c0ba

import Definitions.hex_9b.hex_b7.Def_SscCounter
import Theorems.hex_80.hex_9b.Thm_ssc_tm_counter_step
import Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment
private theorem appendRun {lo hi : ℤ} {x y z : Ssc.Cfg 4 × ℤ} {t u : ℕ}
    (a : Ssc.Segment Ssc.assignmentCounter lo hi x t y)
    (b : Ssc.Segment Ssc.assignmentCounter lo hi y u z) :
    Ssc.Segment Ssc.assignmentCounter lo hi x (t+u) z := by
  induction a with
  | stop => simpa using b
  | cons bounds step _ ih => simpa [Nat.succ_add] using Ssc.Segment.cons bounds step (ih b)

private theorem bitsBound (x : List Bool) : Ssc.bitsValue x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b xs ih => cases b <;> simp [Ssc.bitsValue,pow_succ] at * <;> omega

private theorem bitsInject {x y : List Bool} (len : x.length=y.length)
    (value : Ssc.bitsValue x=Ssc.bitsValue y) : x=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons c ys => simp at len
  | cons b xs ih =>
    cases y with
    | nil => simp at len
    | cons c ys =>
      have tailLen : xs.length=ys.length := by simpa using len
      cases b <;> cases c
      · change 0+2*Ssc.bitsValue xs=0+2*Ssc.bitsValue ys at value
        exact congrArg (false :: ·) (ih tailLen (by omega))
      · change 0+2*Ssc.bitsValue xs=1+2*Ssc.bitsValue ys at value
        omega
      · change 1+2*Ssc.bitsValue xs=0+2*Ssc.bitsValue ys at value
        omega
      · change 1+2*Ssc.bitsValue xs=1+2*Ssc.bitsValue ys at value
        exact congrArg (true :: ·) (ih tailLen (by omega))

private theorem zeroValue (n : ℕ) : Ssc.bitsValue (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0+2*Ssc.bitsValue (List.replicate n false)=0
    simp [ih]

private theorem maxValue (n : ℕ) : Ssc.bitsValue (List.replicate n true)+1 = 2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [List.replicate_succ,Ssc.bitsValue,pow_succ] at *; omega

private theorem shapes (xs : List Bool) :
    (∃ k ys, xs=List.replicate k true++false::ys ∧
      Ssc.nextBits xs=some (List.replicate k false++true::ys)) ∨ xs=List.replicate xs.length true := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons b xs ih =>
    cases b with
    | false => exact Or.inl ⟨0,xs,rfl,rfl⟩
    | true =>
      rcases ih with ⟨k,ys,e,n⟩|all
      · exact Or.inl ⟨k+1,ys,by simp [List.replicate_succ,e],by simp [Ssc.nextBits,n,List.replicate_succ]⟩
      · exact Or.inr (by simpa [List.replicate_succ] using congrArg (true::·) all)

private theorem succValue {xs ys : List Bool} (step : Ssc.nextBits xs=some ys) :
    ys.length=xs.length ∧ Ssc.bitsValue ys=Ssc.bitsValue xs+1 := by
  induction xs generalizing ys with
  | nil => simp [Ssc.nextBits] at step
  | cons bit tail ih =>
    cases bit with
    | false =>
      simp [Ssc.nextBits] at step
      subst ys; simp [Ssc.bitsValue,Nat.add_comm]
    | true =>
      cases n : Ssc.nextBits tail with
      | none => simp [Ssc.nextBits,n] at step
      | some rest =>
        simp [Ssc.nextBits,n] at step
        subst ys
        obtain ⟨len,val⟩ := ih n
        simp [Ssc.bitsValue,len] at *; omega

theorem solution (n : ℕ) :
    (∀ xs : List Bool, xs.length=n →
      ∃ t ≤ 1+(3*n+4)*Ssc.bitsValue xs,
        Ssc.after Ssc.assignmentCounter (Ssc.counterInput n) t = some (Ssc.counterVisit xs)) ∧
    ∃ t ≤ (3*n+4)*2^n+1, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput n)
      (fun out => out=[]) t (n+2) := by
  let input := Ssc.counterInput n
  let initial : Ssc.Cfg 4 × ℤ := (Turing.TM0.init input,0)
  let hi : ℤ := n+1
  have start : Ssc.after Ssc.assignmentCounter input 0 = some initial := rfl
  have reachable (j : ℕ) (hj : j<2^n) : ∃ xs t, xs.length=n ∧ Ssc.bitsValue xs=j ∧
      t ≤ 1+(3*n+4)*j ∧ Ssc.Segment Ssc.assignmentCounter 0 hi initial t (Ssc.counterVisit xs) := by
    induction j with
    | zero =>
      let xs := List.replicate n false
      have zero : Ssc.bitsValue xs=0 := zeroValue n
      have move : Ssc.advance Ssc.assignmentCounter initial = some (Ssc.counterVisit xs) := by
        dsimp [initial,input,Ssc.counterInput,xs,Ssc.counterVisit,Ssc.bit,Ssc.advance,
          Ssc.displacement,Ssc.assignmentCounter,Turing.TM0.step,Turing.TM0.init,Turing.Tape.mk₁,Ssc.counterCfg]
        simp only [List.map_replicate]
        rfl
      exact ⟨xs,1,List.length_replicate,zero,by omega,
        .cons (show (0:ℤ) ≤ 0 ∧ 0 ≤ hi from ⟨le_rfl,by dsimp [hi]; omega⟩) move
          (.stop _ (show (0:ℤ) ≤ 1 ∧ 1 ≤ hi from ⟨by decide,by dsimp [hi]; omega⟩))⟩
    | succ j ih =>
      obtain ⟨xs,t,len,val,limit,run⟩ := ih (Nat.lt_of_succ_lt hj)
      rcases shapes xs with ⟨k,tail,shape,next⟩|all
      · let ys := List.replicate k false++true::tail
        have ⟨len',val'⟩ := succValue next
        have width : k+1+tail.length=n := by simpa [shape,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len
        have inc := (ssc_tm_counter_step k).1 tail
        change Ssc.Segment Ssc.assignmentCounter 0 (((k+1+tail.length:ℕ):ℤ)+1)
          (Ssc.counterVisit (List.replicate k true++false::tail)) _ (Ssc.counterVisit ys) at inc
        rw [width,← shape] at inc
        refine ⟨ys,t+(3*k+4),len'.trans len,val'.trans (by rw [val]),?_,appendRun run inc⟩
        rw [Nat.mul_succ]
        omega
      · rw [len] at all
        have last := maxValue n
        rw [← all,val] at last
        omega
  constructor
  · intro xs len
    have fits := bitsBound xs
    rw [len] at fits
    obtain ⟨ys,t,len',val,limit,seg⟩ := reachable (Ssc.bitsValue xs) fits
    have eq := bitsInject (len'.trans len.symm) val
    subst ys
    exact ⟨t,limit,by simpa using (ssc_tm_segment input start seg).1⟩
  · have pos := Nat.two_pow_pos n
    obtain ⟨xs,t,len,val,limit,seg⟩ := reachable (2^n-1) (by omega)
    have max := maxValue n
    have all : xs=List.replicate n true := bitsInject (len.trans List.length_replicate.symm) (by omega)
    rw [all] at seg
    have ⟨done,halt⟩ := (ssc_tm_counter_step n).2
    have full := appendRun seg done
    have ⟨endRun,visits⟩ := ssc_tm_segment input start full
    let last := Ssc.counterCfg 2 (List.replicate n .zero++[.sep]) [.sep] (n+1)
    have cap : t+(2*n+1) ≤ (3*n+4)*2^n+1 := by
      have partition : (3*n+4)*(2^n-1)+(3*n+4) = (3*n+4)*2^n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    refine ⟨t+(2*n+1),cap,last.1,last.2,0,hi,[],by simpa using endRun,halt,?_,rfl,le_rfl,?_,?_,?_⟩
    · constructor
      · exact fun i => Fin.elim0 i
      · rfl
    · dsimp [input,Ssc.counterInput,hi]
      simp
    · dsimp [hi]; omega
    · intro j hj c p here
      apply visits j hj (c,p)
      simpa using here
