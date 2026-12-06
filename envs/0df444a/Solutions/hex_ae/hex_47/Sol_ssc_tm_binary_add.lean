-- Prove2me | solution 1 for ssc_tm_binary_add
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:25.152157+00:00
-- url     : https://prove2.me/submissions/5d513619-1ce8-4cf4-a516-d6ecf6372075

import Definitions.hex_48.hex_69.Def_SscArithmetic
private theorem addRun (xs : List (Bool × Bool)) (c : Bool) (L suffix : List Ssc.Symbol)
    (p lo hi : ℤ) (low : lo≤p) (high : p+2*(xs.length:ℤ)≤hi) :
    let out := Ssc.addPairs xs c
    Ssc.Segment Ssc.addMachine lo hi
      (Ssc.arithmeticCfg (Ssc.addRead c) L (Ssc.pairWord xs++ .sep::suffix) p) (3*xs.length)
      (Ssc.arithmeticCfg (Ssc.addRead out.2) ((Ssc.pairWord out.1).reverse++L) (.sep::suffix)
        (p+2*(xs.length:ℤ))) := by
  induction xs generalizing c L p with
  | nil =>
    simpa [Ssc.addPairs,Ssc.pairWord] using Ssc.Segment.stop (M:=Ssc.addMachine)
      (Ssc.arithmeticCfg (Ssc.addRead c) L (.sep::suffix) p) (show lo≤p ∧ p≤hi by simpa using And.intro low high)
  | cons ab xs ih =>
    obtain ⟨a,b⟩ := ab
    let R := Ssc.pairWord xs++ .sep::suffix
    let sum := Ssc.bitSum a b c
    let carry := Ssc.bitCarry a b c
    have bounds : p+2+2*(xs.length:ℤ)≤hi := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at high; omega
    have read : Ssc.advance Ssc.addMachine (Ssc.arithmeticCfg (Ssc.addRead c) L (Ssc.bit a::Ssc.bit b::R) p) =
        some (Ssc.arithmeticCfg (Ssc.addRemember c a) (Ssc.bit a::L) (Ssc.bit b::R) (p+1)) := by
      cases a <;> cases c <;> rfl
    have write : Ssc.advance Ssc.addMachine (Ssc.arithmeticCfg (Ssc.addRemember c a) (Ssc.bit a::L) (Ssc.bit b::R) (p+1)) =
        some (Ssc.arithmeticCfg (Ssc.addMove carry) (Ssc.bit a::L) (Ssc.bit sum::R) (p+1)) := by
      cases a <;> cases b <;> cases c <;> simp [Ssc.advance,Ssc.displacement,Ssc.addMachine,Ssc.arithmeticCfg,
        Ssc.addRemember,Ssc.addMove,Ssc.bitCarry,Ssc.bitSum,Ssc.bit,sum,carry,Turing.TM0.step,Turing.Tape.mk₂,Turing.Tape.write] <;> rfl
    have move : Ssc.advance Ssc.addMachine (Ssc.arithmeticCfg (Ssc.addMove carry) (Ssc.bit a::L) (Ssc.bit sum::R) (p+1)) =
        some (Ssc.arithmeticCfg (Ssc.addRead carry) (Ssc.bit sum::Ssc.bit a::L) R (p+1+1)) := by
      cases carry <;> rfl
    have z0 : lo≤p ∧ p≤hi := ⟨low,by omega⟩
    have z1 : lo≤p+1 ∧ p+1≤hi := by omega
    have tail := ih carry (Ssc.bit sum::Ssc.bit a::L) (p+1+1) (by omega) (by omega)
    have combined := Ssc.Segment.cons z0 read (Ssc.Segment.cons z1 write (Ssc.Segment.cons z1 move tail))
    have position : p+1+1+2*(xs.length:ℤ)=p+2*((xs.length+1:ℕ):ℤ) := by push_cast; ring
    simpa [Ssc.pairWord,Ssc.addPairs,R,sum,carry,position,List.append_assoc,Nat.mul_succ] using combined

private theorem addValue (xs : List (Bool × Bool)) (c : Bool) :
    (Ssc.addPairs xs c).1.map Prod.fst=xs.map Prod.fst ∧
    Ssc.bitsValue ((Ssc.addPairs xs c).1.map Prod.snd) + (if (Ssc.addPairs xs c).2 then 2^xs.length else 0) =
      Ssc.bitsValue (xs.map Prod.fst) + Ssc.bitsValue (xs.map Prod.snd) + (if c then 1 else 0) := by
  induction xs generalizing c with
  | nil => cases c <;> decide
  | cons ab xs ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨first,tail⟩ := ih (Ssc.bitCarry a b c)
    constructor
    · simp [Ssc.addPairs,first]
    · have digit : (if Ssc.bitSum a b c then 1 else 0) + 2*(if Ssc.bitCarry a b c then 1 else 0) =
          (if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0) := by
        cases a <;> cases b <;> cases c <;> decide
      simp only [Ssc.addPairs,List.map_cons,List.length_cons,pow_succ]
      change (if Ssc.bitSum a b c then 1 else 0) + 2*Ssc.bitsValue _ + _ =
        (if a then 1 else 0)+2*Ssc.bitsValue _ + ((if b then 1 else 0)+2*Ssc.bitsValue _) + _
      cases h : (Ssc.addPairs xs (Ssc.bitCarry a b c)).2 <;> simp [h] at tail ⊢ <;> omega

theorem solution (xs : List (Bool × Bool)) (c : Bool) (leftTape suffix : List Ssc.Symbol) (p : ℤ) :
    let result := Ssc.addPairs xs c
    let hi := p+2*(xs.length:ℤ)
    let last := Ssc.arithmeticCfg (Ssc.addRead result.2) ((Ssc.pairWord result.1).reverse++leftTape)
      (.sep::suffix) hi
    Ssc.Segment Ssc.addMachine p hi
      (Ssc.arithmeticCfg (Ssc.addRead c) leftTape (Ssc.pairWord xs++ .sep::suffix) p) (3*xs.length) last ∧
    Turing.TM0.step Ssc.addMachine last.1=none ∧
    result.1.map Prod.fst=xs.map Prod.fst ∧
    Ssc.bitsValue (result.1.map Prod.snd) + (if result.2 then 2^xs.length else 0) =
      Ssc.bitsValue (xs.map Prod.fst) + Ssc.bitsValue (xs.map Prod.snd) + (if c then 1 else 0) := by
  dsimp only
  refine ⟨addRun xs c leftTape suffix p p (p+2*(xs.length:ℤ)) le_rfl le_rfl,?_,addValue xs c⟩
  cases (Ssc.addPairs xs c).2 <;> rfl
