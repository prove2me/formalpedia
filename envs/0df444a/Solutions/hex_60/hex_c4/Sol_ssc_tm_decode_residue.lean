-- Prove2me | solution 1 for ssc_tm_decode_residue
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.952323+00:00
-- url     : https://prove2.me/submissions/7b552155-cf5f-4595-ab9c-e7adf498a675

import Definitions.hex_28.hex_9f.Def_SscInputs
import Definitions.hex_e6.hex_0f.Def_SscTapes
private def flagState (flag : Bool) : Fin 6 := if flag then 1 else 0

private theorem scan (xs : List Bool) (flag : Bool) (T : Turing.Tape Ssc.Symbol)
    (p lo hi : ℤ) (low : lo ≤ p) (high : p + xs.length + 1 ≤ hi)
    (word : Ssc.outputAt (q := 5) ⟨0,T⟩ xs) :
    ∃ finish : Turing.Tape Ssc.Symbol,
      Ssc.Segment Ssc.zeroTest lo hi (⟨flagState flag,T⟩,p)
        (xs.length+4) (⟨5,finish⟩,p+xs.length) ∧
      Ssc.outputAt (q := 5) ⟨5,finish⟩ [flag || xs.any id] := by
  induction xs generalizing flag T p with
  | nil =>
    have head : T.head = .sep := by simpa using word.2
    let A := T.write (Ssc.bit flag)
    let B := A.move .right
    let C := B.write .sep
    let D := C.move .left
    simp only [List.length_nil, Nat.cast_zero, add_zero] at high
    have h0 : lo ≤ p ∧ p ≤ hi := ⟨low, by omega⟩
    have h1 : lo ≤ p+1 ∧ p+1 ≤ hi := ⟨by omega, high⟩
    refine ⟨D, ?_, ?_⟩
    · simp only [List.length_nil, Nat.cast_zero, add_zero, Nat.zero_add]
      refine Ssc.Segment.cons (y := (⟨2,A⟩,p)) h0 ?_ ?_
      · cases flag <;> simp [Ssc.advance, Ssc.zeroTest, Ssc.displacement, Turing.TM0.step,
          flagState, head, A, Ssc.bit]
      refine Ssc.Segment.cons (y := (⟨3,B⟩,p+1)) h0 ?_ ?_
      · simp [Ssc.advance, Ssc.zeroTest, Ssc.displacement, Turing.TM0.step, B]
      refine Ssc.Segment.cons (y := (⟨4,C⟩,p+1)) h1 ?_ ?_
      · simp [Ssc.advance, Ssc.zeroTest, Ssc.displacement, Turing.TM0.step, C]
      refine Ssc.Segment.cons (y := (⟨5,D⟩,p)) h1 ?_ (.stop _ h0)
      · simp [Ssc.advance, Ssc.zeroTest, Ssc.displacement, Turing.TM0.step, D]
    · constructor
      · intro i
        have eq : i = 0 := Fin.eq_zero i
        subst i
        change D.nth (0:ℤ) = _
        simp only [D, C, B, A, Turing.Tape.move_left_nth, Turing.Tape.write_nth,
          Turing.Tape.move_right_nth]
        norm_num [Ssc.bit]
      · change D.nth (1:ℤ) = .sep
        simp only [D, C, Turing.Tape.move_left_nth, Turing.Tape.write_nth]
        norm_num
  | cons b xs ih =>
    have head : T.head = Ssc.bit b := by
      have z := word.1 (0 : Fin (b::xs).length)
      cases b <;> simpa [Ssc.bit] using z
    have word' : Ssc.outputAt (q := 5) ⟨0,T.move .right⟩ xs := by
      constructor
      · intro i
        have here := word.1 i.succ
        simpa [Turing.Tape.move_right_nth, Fin.val_succ] using here
      · simpa [Turing.Tape.move_right_nth] using word.2
    have high' : p+1+xs.length+1 ≤ hi := by simpa [add_assoc, add_comm 1 (xs.length:ℤ)] using high
    obtain ⟨out, rest, ok⟩ := ih (flag || b) (T.move .right) (p+1) (by omega) high' word'
    refine ⟨out, ?_, ?_⟩
    · have next : Ssc.advance Ssc.zeroTest (⟨flagState flag,T⟩,p) =
          some (⟨flagState (flag || b),T.move .right⟩,p+1) := by
        cases flag <;> cases b <;> simp [Ssc.advance, Ssc.displacement, Turing.TM0.step,
          Ssc.zeroTest, flagState, head, Ssc.bit]
      have run := Ssc.Segment.cons ⟨low, by omega⟩ next rest
      simpa [Nat.add_assoc, Nat.add_comm 1 xs.length, add_assoc, add_comm 1 (xs.length:ℤ)] using run
    · simpa [Bool.or_assoc] using ok

theorem solution (T : Turing.Tape Ssc.Symbol) (bits : List Bool)
    (input : Ssc.outputAt (q := 5) ⟨0,T⟩ bits) (p : ℤ) :
    ∃ finish : Turing.Tape Ssc.Symbol,
      Ssc.Segment Ssc.zeroTest p (p + bits.length + 1)
        (⟨0,T⟩, p) (bits.length+4) (⟨5,finish⟩, p + bits.length) ∧
      Ssc.outputAt (q := 5) ⟨5,finish⟩ [bits.any id] ∧
      Turing.TM0.step Ssc.zeroTest ⟨5,finish⟩ = none := by
  obtain ⟨out, run, ans⟩ := scan bits false T p p (p+bits.length+1) (le_refl _) (le_refl _) input
  refine ⟨out, run, ?_, ?_⟩
  · simpa using ans
  · simp [Turing.TM0.step, Ssc.zeroTest]
