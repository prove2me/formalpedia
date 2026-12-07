-- Prove2me | solution 1 for PvsNP.NativeSweepVisitEffects.native_ripple_bit_at_binary_time
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T14:22:31.807575+00:00
-- url     : https://prove2.me/submissions/3164cbe5-7338-4da6-bed6-76519f46c84c

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false


namespace PvsNP.NativeSweepVisitEffects

open Function Turing.MultiTapeTM.Universal

def ripple : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, bit :: tail =>
    let r := ripple (carry && bit) tail
    ((xor bit carry) :: r.1, r.2)

def value : List Bool → ℕ
  | [] => 0
  | bit :: tail => bit.toNat + 2 * value tail

theorem ripple_length (carry : Bool) (word : List Bool) :
    (ripple carry word).1.length = word.length := by
  induction word generalizing carry with
  | nil => rfl
  | cons bit tail ih => simp [ripple, ih]

theorem value_lt_pow (word : List Bool) : value word < 2 ^ word.length := by
  induction word with
  | nil => decide
  | cons bit tail ih =>
    cases bit <;> simp only [value, Bool.toNat_false, Bool.toNat_true, List.length_cons,
      pow_succ] <;> omega

theorem ripple_value (carry : Bool) (word : List Bool) :
    value (ripple carry word).1 + 2 ^ word.length * (ripple carry word).2.toNat =
      value word + carry.toNat := by
  induction word generalizing carry with
  | nil => simp [ripple, value]
  | cons bit tail ih =>
    cases bit <;> cases carry
    all_goals
      have h := ih (by exact Bool.false)
      have h' := ih (by exact Bool.true)
      simp only [ripple, Bool.and_false, Bool.and_true,
        Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        value, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true] at *
      nlinarith

def bitCell (bit : Bool) : Option ℕ := some (if bit then 1 else 0)
def lMark : Option ℕ := some 2
def rMark : Option ℕ := some 3
def scanState (carry : Bool) : ℕ := if carry then 2 else 1
def backState (overflow : Bool) : ℕ := if overflow then 4 else 3

def row (state : ℕ) (readSymbol : Option ℕ) (writeSymbol : Option (Option ℕ))
    (movement : SignType) (next : Option ℕ) (out : Option ℕ := none) : Key × Act :=
  (⟨state, none, [readSymbol]⟩, ⟨.zero, [(writeSymbol, movement)], out, next⟩)

def loop (out : ℕ) : Desc :=
  ⟨1, 3, [
    row 3 lMark none .pos (some 2),
    row 4 lMark none .zero none (some out),
    row 1 (bitCell false) none .pos (some 1),
    row 1 (bitCell true) none .pos (some 1),
    row 2 (bitCell false) (some (bitCell true)) .pos (some 1),
    row 2 (bitCell true) (some (bitCell false)) .pos (some 2),
    row 1 rMark none .neg (some 3),
    row 2 rMark none .neg (some 4),
    row 3 (bitCell false) none .neg (some 3),
    row 3 (bitCell true) none .neg (some 3),
    row 4 (bitCell false) none .neg (some 4),
    row 4 (bitCell true) none .neg (some 4)]⟩

def config (q : ℕ) (head : ℤ) (left right : List (Option ℕ)) : SCfg :=
  ⟨some q, 0, [⟨head, left, right⟩]⟩

def behind (q : ℕ) (head : ℤ) (front rear : List (Option ℕ)) : SCfg :=
  config q head front.tail (front.headD none :: rear)

def checkpoint (overflow : Bool) (head : ℤ) (left : List (Option ℕ))
    (bits : List Bool) (right : List (Option ℕ)) : SCfg :=
  config (backState overflow) head left (lMark :: bits.map bitCell ++ rMark :: right)

private theorem start (input : List ℕ) (out : ℕ) (z : ℤ) (l r : List (Option ℕ))
    (emitted : List ℕ) :
    stepOut (loop out) input (config (backState false) z l (lMark :: r), emitted) =
      (config (scanState true) (z+1) (lMark :: l) r, emitted) := by
  simp [stepOut, step, SCfg.key, inputSymbol, config, loop, row, bitCell, lMark, rMark,
    scanState, backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

private theorem scan_bit (input : List ℕ) (out : ℕ) (c bit : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (config (scanState c) z l (bitCell bit :: r), emitted) =
      (config (scanState (c && bit)) (z+1) (bitCell (xor bit c) :: l) r, emitted) := by
  cases c <;> cases bit <;>
    simp [stepOut, step, SCfg.key, inputSymbol, config, loop, row, bitCell, lMark, rMark,
      scanState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, Tape.write,
      moveInput]

private theorem turn (input : List ℕ) (out : ℕ) (c : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (config (scanState c) z l (rMark :: r), emitted) =
      (behind (backState c) (z-1) l (rMark :: r), emitted) := by
  cases c <;>
    simp [stepOut, step, SCfg.key, inputSymbol, config, behind, loop, row, bitCell, lMark, rMark,
      scanState, backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

private theorem back_bit (input : List ℕ) (out : ℕ) (c bit : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (behind (backState c) z (bitCell bit :: l) r, emitted) =
      (behind (backState c) (z-1) l (bitCell bit :: r), emitted) := by
  cases c <;> cases bit <;>
    simp [stepOut, step, SCfg.key, inputSymbol, config, behind, loop, row, bitCell, lMark, rMark,
      backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

theorem scan (input : List ℕ) (out : ℕ) (bits : List Bool) (carry : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[bits.length]
      (config (scanState carry) z l (bits.map bitCell ++ r), emitted) =
      (config (scanState (ripple carry bits).2) (z + bits.length)
        ((ripple carry bits).1.reverse.map bitCell ++ l) r, emitted) := by
  induction bits generalizing carry z l with
  | nil => simp [ripple]
  | cons bit tail ih =>
    simp only [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    rw [scan_bit, ih]
    simp only [ripple, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, Nat.cast_succ]
    congr 2
    omega

theorem rewind (input : List ℕ) (out : ℕ) (revBits : List Bool) (carry : Bool) (z : ℤ)
    (l r : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[revBits.length]
      (behind (backState carry) z (revBits.map bitCell ++ l) r, emitted) =
      (behind (backState carry) (z - revBits.length) l (revBits.reverse.map bitCell ++ r),
        emitted) := by
  induction revBits generalizing z r with
  | nil => simp
  | cons bit tail ih =>
    simp only [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    rw [back_bit, ih]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, Nat.cast_succ]
    congr 2
    omega

/-- One full increment and rewind has a fixed clock and leaves the carry as the overflow flag. -/
theorem round (input : List ℕ) (out : ℕ) (z : ℤ) (left : List (Option ℕ))
    (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[2 * (bits.length + 1)]
      (checkpoint false z left bits right, emitted) =
      (checkpoint (ripple true bits).2 z left (ripple true bits).1 right, emitted) := by
  rw [show 2 * (bits.length + 1) = bits.length + (1 + (bits.length + 1)) by omega]
  simp only [iterate_add_apply, iterate_one]
  unfold checkpoint
  simp only [List.cons_append]
  rw [start, scan, turn]
  have length : (ripple true bits).1.reverse.length = bits.length := by
    rw [List.length_reverse, ripple_length]
  conv_lhs => rw [← length]
  rw [rewind]
  simp only [List.reverse_reverse, length, behind, List.tail_cons, List.headD_cons]
  congr 2
  omega

/-- The overflow dock emits its unique final output and silently halts. -/
theorem emit_after_overflow (input : List ℕ) (out : ℕ) (z : ℤ) (left : List (Option ℕ))
    (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    stepOut (loop out) input (checkpoint true z left bits right, emitted) =
      (⟨none, 0, [⟨z, left, lMark :: bits.map bitCell ++ rMark :: right⟩]⟩, emitted ++ [out]) := by
  simp [stepOut, step, SCfg.key, inputSymbol, checkpoint, config, loop, row, bitCell, lMark, rMark,
    backState, Act.apply, applyTapes, Tape.apply, Tape.move, Tape.read, moveInput]

def wordAt (k : ℕ) : ℕ → List Bool
  | 0 => List.replicate k false
  | n + 1 => (ripple true (wordAt k n)).1

theorem wordAt_length (k n : ℕ) : (wordAt k n).length = k := by
  induction n with
  | zero => simp [wordAt]
  | succ n ih => simp [wordAt, ripple_length, ih]

private theorem value_replicate_zero (k : ℕ) : value (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, ih]

theorem wordAt_value (k n : ℕ) (hn : n < 2 ^ k) : value (wordAt k n) = n := by
  induction n with
  | zero => simp [wordAt, value_replicate_zero]
  | succ n ih =>
    have e := ripple_value true (wordAt k n)
    rw [wordAt_length, ih (by omega)] at e
    change value (wordAt k (n+1)) + 2^k * (ripple true (wordAt k n)).2.toNat =
      n + 1 at e
    cases h : (ripple true (wordAt k n)).2 <;> rw [h] at e <;> simp only [
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e <;> omega

theorem wordAt_carry (k n : ℕ) (hn : n < 2 ^ k) :
    (ripple true (wordAt k n)).2 = decide (n + 1 = 2 ^ k) := by
  have e := ripple_value true (wordAt k n)
  rw [wordAt_length, wordAt_value k n hn] at e
  have bound := value_lt_pow (wordAt k (n+1))
  rw [wordAt_length] at bound
  change value (wordAt k (n+1)) + 2^k * (ripple true (wordAt k n)).2.toNat = n + 1 at e
  cases h : (ripple true (wordAt k n)).2
  · rw [h] at e
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at e
    simp [show n+1 ≠ 2^k by omega]
  · rw [h] at e
    simp only [Bool.toNat_true, Nat.mul_one] at e
    simp [show n+1 = 2^k by omega]

/-- The counter reaches each round checkpoint, including the overflow checkpoint, without output. -/
theorem run_checkpoint (input : List ℕ) (out k n : ℕ) (hn : n ≤ 2^k) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[2 * (k + 1) * n]
      (checkpoint false z left (wordAt k 0) right, emitted) =
      (checkpoint (decide (n = 2^k)) z left (wordAt k n) right, emitted) := by
  induction n with
  | zero => simp [Nat.ne_of_lt (Nat.two_pow_pos k)]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih (by omega)]
    simp only [show n ≠ 2^k by omega, decide_false]
    have h := round input out z left (wordAt k n) right emitted
    rw [wordAt_length, wordAt_carry k n (by omega)] at h
    exact h

private theorem output_prefix (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) (t : ℕ) :
    c.2 <+: ((stepOut d x)^[t] c).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.trans ⟨_, rfl⟩

private theorem halted_iterate (d : Desc) (x : List ℕ) (c : SCfg × List ℕ)
    (hc : c.1.state = none) (t : ℕ) : (stepOut d x)^[t] c = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ih]; simp [stepOut, step, hc]

/-- Relative to the supplied checkpoint, the first output appears exactly at the step after
overflow reaches the left marker. The live-state flag changes at the same clock. -/
theorem run_output_clock (input : List ℕ) (out k time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
    let clock := 2 * (k + 1) * 2^k
    let c := (stepOut (loop out) input)^[time]
      (checkpoint false z left (wordAt k 0) right, emitted)
    (c.2, c.1.state.isNone) =
      if time ≤ clock then (emitted, false) else (emitted ++ [out], true) := by
  let c₀ := (checkpoint false z left (wordAt k 0) right, emitted)
  let clock := 2 * (k + 1) * 2^k
  let next := stepOut (loop out) input
  let cH := (checkpoint true z left (wordAt k (2^k)) right, emitted)
  let final : SCfg × List ℕ :=
    (⟨none, 0, [⟨z, left, lMark :: (wordAt k (2^k)).map bitCell ++ rMark :: right⟩]⟩,
      emitted ++ [out])
  have runH : next^[clock] c₀ = cH := by
    simpa [clock, c₀, next, cH] using run_checkpoint input out k (2^k) le_rfl z left right emitted
  have halt : next^[clock+1] c₀ = final := by
    rw [iterate_succ_apply', runH]
    exact emit_after_overflow input out z left (wordAt k (2^k)) right emitted
  change ((next^[time] c₀).2, (next^[time] c₀).1.state.isNone) =
    if time ≤ clock then (emitted, false) else (emitted ++ [out], true)
  split_ifs with h
  · have e : next^[clock - time] (next^[time] c₀) = cH := by
      rw [← iterate_add_apply, show clock - time + time = clock by omega, runH]
    have p₁ : emitted <+: (next^[time] c₀).2 := output_prefix (loop out) input c₀ time
    have p₂ := output_prefix (loop out) input (next^[time] c₀) (clock - time)
    change (next^[time] c₀).2 <+: (next^[clock - time] (next^[time] c₀)).2 at p₂
    rw [e] at p₂
    have hp : (next^[time] c₀).2 = emitted := by
      obtain ⟨suffix, h₂⟩ := p₂
      change (next^[time] c₀).2 ++ suffix = emitted at h₂
      have len₁ := List.IsPrefix.length_le p₁
      have len₂ := congrArg List.length h₂
      simp only [List.length_append] at len₂
      have : suffix = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [this] using h₂
    have hs : (next^[time] c₀).1.state ≠ none := by
      intro hc
      have hh := halted_iterate (loop out) input (next^[time] c₀) hc (clock - time)
      change next^[clock - time] (next^[time] c₀) = next^[time] c₀ at hh
      rw [e] at hh
      rw [← hh] at hc
      simp [cH, checkpoint, config] at hc
    rw [hp]
    cases he : (next^[time] c₀).1.state with
    | none => exact (hs he).elim
    | some q => rfl
  · have e : next^[time] c₀ = final := by
      rw [show time = (time - (clock + 1)) + (clock+1) by omega, iterate_add_apply, halt]
      exact halted_iterate (loop out) input final rfl (time - (clock + 1))
    rw [e]
    rfl

#print axioms run_checkpoint
#print axioms run_output_clock

/-- The configuration at a relative microstep of a live sweep, computed
from the bits at its starting checkpoint. The boundary is included. -/
def roundPhase (z : ℤ) (left : List (Option ℕ)) (bits : List Bool)
    (right : List (Option ℕ)) (phase : ℕ) : SCfg :=
  if phase = 0 then checkpoint false z left bits right
  else if phase ≤ bits.length+1 then
    let count := phase-1
    let advanced := ripple true (bits.take count)
    config (scanState advanced.2) (z+1+(count : ℤ))
      (advanced.1.reverse.map bitCell ++ lMark :: left)
      ((bits.drop count).map bitCell ++ rMark :: right)
  else
    let result := ripple true bits
    let count := phase-(bits.length+2)
    let reversed := result.1.reverse
    behind (backState result.2) (z+(bits.length : ℤ)-(count : ℤ))
      ((reversed.drop count).map bitCell ++ lMark :: left)
      ((reversed.take count).reverse.map bitCell ++ rMark :: right)

private theorem round_forward (input : List ℕ) (out : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (a b : List Bool) (right : List (Option ℕ))
    (emitted : List ℕ) :
    (stepOut (loop out) input)^[a.length+1]
      (checkpoint false z left (a ++ b) right, emitted) =
      (config (scanState (ripple true a).2) (z+1+a.length)
        ((ripple true a).1.reverse.map bitCell ++ lMark :: left)
        (b.map bitCell ++ rMark :: right), emitted) := by
  rw [iterate_add_apply, iterate_one]
  unfold checkpoint
  simp only [List.map_append, List.append_assoc, List.cons_append]
  rw [start, scan]

private theorem round_turn (input : List ℕ) (out : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ))
    (emitted : List ℕ) :
    (stepOut (loop out) input)^[bits.length+2]
      (checkpoint false z left bits right, emitted) =
      (behind (backState (ripple true bits).2) (z+bits.length)
        ((ripple true bits).1.reverse.map bitCell ++ lMark :: left)
        (rMark :: right), emitted) := by
  have forward := round_forward input out z left bits [] right emitted
  simp only [List.append_nil, List.map_nil, List.nil_append] at forward
  rw [show bits.length+2=1+(bits.length+1) by omega, iterate_add_apply, iterate_one, forward, turn]
  congr 2
  omega

theorem run_at_round_phase (input : List ℕ) (out : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ))
    (emitted : List ℕ) (phase : ℕ) (within : phase ≤ 2*(bits.length+1)) :
    (stepOut (loop out) input)^[phase] (checkpoint false z left bits right, emitted) =
      (roundPhase z left bits right phase, emitted) := by
  by_cases zero : phase = 0
  · subst phase
    simp [roundPhase]
  · by_cases forwards : phase ≤ bits.length+1
    · have countBound : phase-1 ≤ bits.length := by omega
      have phaseLength : (bits.take (phase-1)).length = phase-1 :=
        List.length_take_of_le countBound
      have forward := round_forward input out z left (bits.take (phase-1))
        (bits.drop (phase-1)) right emitted
      rw [phaseLength, List.take_append_drop, Nat.sub_add_cancel (by omega : 1 ≤ phase)] at forward
      simpa only [roundPhase, if_neg zero, if_pos forwards] using forward
    · let count := phase-(bits.length+2)
      let reversed := (ripple true bits).1.reverse
      have lastLength : reversed.length = bits.length := by simp [reversed, ripple_length]
      have countBound : count ≤ reversed.length := by rw [lastLength]; dsimp [count]; omega
      have len : (reversed.take count).length = count := List.length_take_of_le countBound
      have splitReversed : (reversed.take count).map bitCell ++
          ((reversed.drop count).map bitCell ++ lMark :: left) = reversed.map bitCell ++ lMark :: left := by
        rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
      have latter := rewind input out (reversed.take count) (ripple true bits).2
        (z+bits.length) ((reversed.drop count).map bitCell ++ lMark :: left) (rMark :: right) emitted
      rw [len, splitReversed] at latter
      have elapsed : phase = count+(bits.length+2) := by dsimp [count]; omega
      conv_lhs => rw [elapsed, iterate_add_apply, round_turn]
      simpa only [roundPhase, if_neg zero, if_neg forwards, count, reversed] using latter

theorem run_after_overflow (input : List ℕ) (out : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ))
    (emitted : List ℕ) (steps : ℕ) (positive : 0 < steps) :
    (stepOut (loop out) input)^[steps] (checkpoint true z left bits right, emitted) =
      stepOut (loop out) input (checkpoint true z left bits right, emitted) := by
  rw [show steps = (steps-1)+1 by omega, iterate_add_apply, iterate_one]
  have halted : (stepOut (loop out) input (checkpoint true z left bits right, emitted)).1.state = none := by
    rw [emit_after_overflow]
  exact halted_iterate (loop out) input _ halted (steps-1)

#print axioms run_at_round_phase
#print axioms run_after_overflow

end PvsNP.NativeSweepVisitEffects

set_option autoImplicit false

namespace PvsNP.NativeSweepVisitEffects

open Function Turing.MultiTapeTM.Universal

/-- Decode a marked counter word directly from its numeric value. -/
def fastBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | width+1, n => n.testBit 0 :: fastBits width (n/2)

@[simp] theorem fastBits_length (width n : ℕ) : (fastBits width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [fastBits, ih]

theorem fastBits_value (bits : List Bool) : fastBits bits.length (value bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change (value (b::bs)).testBit 0 :: fastBits bs.length (value (b::bs)/2) = b::bs
    have div : value (b::bs)/2 = value bs := by
      cases b <;> simp only [value, Bool.toNat_false, Bool.toNat_true] <;> omega
    have bit : (value (b::bs)).testBit 0 = b := by
      rw [Nat.testBit_zero]
      cases b
      · rw [decide_eq_false_iff_not]
        simp only [value, Bool.toNat_false]
        omega
      · rw [decide_eq_true_iff]
        simp only [value, Bool.toNat_true]
        omega
    rw [div, bit, ih]

theorem fastBits_index (width n i : ℕ) (bound : i < width) :
    (fastBits width n)[i]'(by simpa) = n.testBit i := by
  induction width generalizing n i with
  | zero => omega
  | succ width ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show (fastBits (width+1) n)[i+1]'(by simpa using bound) =
        (fastBits width (n/2))[i]'(by simpa using Nat.lt_of_succ_lt_succ bound) by rfl,
        ih (n/2) i (Nat.lt_of_succ_lt_succ bound), Nat.testBit_div_two]

theorem fastBits_mod (width n : ℕ) : fastBits width (n%2^width) = fastBits width n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have bound : i < width := by simpa using hi
  rw [fastBits_index width (n%2^width) i bound, fastBits_index width n i bound]
  simp [Nat.testBit_mod_two_pow, bound]

theorem wordAt_value_mod (width n : ℕ) : value (wordAt width n) = n%2^width := by
  induction n with
  | zero =>
    have zeros (m : ℕ) : value (List.replicate m false) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, value, ih]
    simpa [wordAt] using zeros width
  | succ n ih =>
    have inc := ripple_value true (wordAt width n)
    have bound := value_lt_pow (wordAt width (n+1))
    rw [wordAt_length] at inc bound
    change value (wordAt width (n+1)) + 2^width * (ripple true (wordAt width n)).2.toNat =
      value (wordAt width n)+1 at inc
    calc
      _ = (value (wordAt width (n+1)) + 2^width * (ripple true (wordAt width n)).2.toNat)%2^width := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
      _ = _ := by rw [inc, ih, Nat.mod_add_mod]

theorem wordAt_eq_fastBits (width n : ℕ) : wordAt width n = fastBits width n := by
  have direct := (fastBits_value (wordAt width n)).symm
  rw [wordAt_length, wordAt_value_mod, fastBits_mod] at direct
  exact direct

theorem ripple_fastBits (width n : ℕ) :
    (ripple true (fastBits width n)).1 = fastBits width (n+1) := by
  simp only [← wordAt_eq_fastBits]
  rfl

def sweepStride (width : ℕ) : ℕ := 2*(width+1)
def overflowClock (width : ℕ) : ℕ := sweepStride width * 2^width

/-- Exact query using one division and one remainder, direct binary
decoding, and at most one partial sweep. -/
def clockSample (input : List ℕ) (out width time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) : SCfg × List ℕ :=
  if time < overflowClock width then
    (roundPhase z left (fastBits width (time/sweepStride width)) right
      (time%sweepStride width), emitted)
  else
    let final := (checkpoint true z left (fastBits width 0) right, emitted)
    if time = overflowClock width then final else stepOut (loop out) input final

theorem run_eq_clockSample (input : List ℕ) (out width time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[time]
      (checkpoint false z left (fastBits width 0) right, emitted) =
      clockSample input out width time z left right emitted := by
  let stride := sweepStride width
  let clock := overflowClock width
  let q := time/stride
  let r := time%stride
  let next := stepOut (loop out) input
  have stridePositive : 0 < stride := by simp [stride, sweepStride]
  have modulo : r < stride := Nat.mod_lt _ stridePositive
  have decomposed : time = r+stride*q := (Nat.mod_add_div _ _).symm
  have finish : next^[clock] (checkpoint false z left (fastBits width 0) right, emitted) =
      (checkpoint true z left (fastBits width 0) right, emitted) := by
    have endBits : wordAt width (2^width) = fastBits width 0 := by
      rw [wordAt_eq_fastBits, ← fastBits_mod width (2^width), Nat.mod_self]
    have finalRound := run_checkpoint input out width (2^width) le_rfl z left right emitted
    rw [endBits, wordAt_eq_fastBits width 0] at finalRound
    simpa [clock, overflowClock, sweepStride, next] using finalRound
  by_cases early : time < clock
  · have small : q < 2^width := (Nat.div_lt_iff_lt_mul stridePositive).2 (by
      simpa [clock, overflowClock, stride, Nat.mul_comm] using early)
    have checkpointEq : next^[stride*q] (checkpoint false z left (fastBits width 0) right, emitted) =
        (checkpoint false z left (fastBits width q) right, emitted) := by
      have reached := run_checkpoint input out width q small.le z left right emitted
      rw [wordAt_eq_fastBits width 0, wordAt_eq_fastBits width q] at reached
      simpa [stride, sweepStride, next, small.ne] using reached
    have phaseBound : r ≤ 2*((fastBits width q).length+1) := by
      simpa [stride, sweepStride] using modulo.le
    unfold clockSample
    rw [if_pos early]
    change next^[time] _ = (roundPhase z left (fastBits width q) right r, emitted)
    rw [decomposed, iterate_add_apply, checkpointEq]
    exact run_at_round_phase input out z left (fastBits width q) right emitted r phaseBound
  · unfold clockSample
    rw [if_neg early]
    by_cases atEnd : time = clock
    · rw [if_pos atEnd, atEnd]
      exact finish
    · rw [if_neg atEnd]
      have after : clock < time := by omega
      have startTail : time = (time-clock)+clock := by omega
      change next^[time] _ = next (checkpoint true z left (fastBits width 0) right, emitted)
      conv_lhs => rw [startTail, iterate_add_apply, finish]
      exact run_after_overflow input out z left (fastBits width 0) right emitted (time-clock)
        (by omega)

/-- Any well-marked initial word is the corresponding entry point of
the all-zero sweep. The closed formula skips directly past that prefix. -/
theorem run_eq_clockSample_of_bits (input : List ℕ) (out time : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    (stepOut (loop out) input)^[time] (checkpoint false z left bits right, emitted) =
      clockSample input out bits.length (time+sweepStride bits.length * value bits)
        z left right emitted := by
  rw [← run_eq_clockSample, iterate_add_apply]
  have small := value_lt_pow bits
  have start := run_checkpoint input out bits.length (value bits) small.le z left right emitted
  rw [wordAt_eq_fastBits bits.length (value bits), fastBits_value, wordAt_eq_fastBits bits.length 0] at start
  simp only [sweepStride, small.ne, decide_false] at start ⊢
  rw [start]

/-- The exact remaining clock is linear in the number of counter values
left, even from a nonzero word supplied by setup. -/
theorem run_output_clock_of_bits (input : List ℕ) (out time : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    let remaining := sweepStride bits.length * (2^bits.length-value bits)
    let native := (stepOut (loop out) input)^[time] (checkpoint false z left bits right, emitted)
    (native.2, native.1.state.isNone) =
      if time ≤ remaining then (emitted, false) else (emitted ++ [out], true) := by
  dsimp only
  let stride := sweepStride bits.length
  let offset := stride * value bits
  let full := stride * 2^bits.length
  have offsetBound : offset ≤ full := Nat.mul_le_mul_left _ (value_lt_pow bits).le
  have condition : time+offset ≤ full ↔ time ≤ stride*(2^bits.length-value bits) := by
    rw [Nat.mul_sub_left_distrib]
    change time+offset ≤ full ↔ time ≤ full-offset
    omega
  have shifted := run_eq_clockSample_of_bits input out time z left bits right emitted
  rw [← run_eq_clockSample] at shifted
  rw [shifted]
  have observed := run_output_clock input out bits.length (time+offset) z left right emitted
  dsimp only at observed
  rw [wordAt_eq_fastBits bits.length 0] at observed
  change _ = (if time+offset ≤ full then (emitted, false) else (emitted ++ [out], true)) at observed
  simpa only [condition] using observed

#print axioms wordAt_eq_fastBits
#print axioms run_eq_clockSample
#print axioms run_eq_clockSample_of_bits
#print axioms run_output_clock_of_bits

end PvsNP.NativeSweepVisitEffects

set_option autoImplicit false

namespace PvsNP.NativeSweepVisitEffects

open Function Turing.MultiTapeTM.Universal

/-- Read cells in spatial order across the current zipper. -/
def orderedCells (cfg : SCfg) : List (Option ℕ) :=
  let tape := cfg.workTapes.headD default
  tape.left.reverse ++ tape.right

private theorem ordered_behind (state : ℕ) (head : ℤ) (front rear : List (Option ℕ))
    (nonempty : front ≠ []) : orderedCells (behind state head front rear) = front.reverse ++ rear := by
  cases front with
  | nil => exact (nonempty rfl).elim
  | cons a rest => simp [orderedCells, behind, config, List.reverse_cons, List.append_assoc]

def phaseBits (bits : List Bool) (phase : ℕ) : List Bool :=
  if phase = 0 then bits
  else if phase ≤ bits.length+1 then
    (ripple true (bits.take (phase-1))).1 ++ bits.drop (phase-1)
  else (ripple true bits).1

theorem roundPhase_cells (z : ℤ) (left right : List (Option ℕ))
    (bits : List Bool) (phase : ℕ) :
    orderedCells (roundPhase z left bits right phase) =
      left.reverse ++ lMark :: (phaseBits bits phase).map bitCell ++ rMark :: right := by
  by_cases zero : phase = 0
  · simp [roundPhase, phaseBits, zero, orderedCells, checkpoint, config, List.append_assoc]
  · by_cases forwards : phase ≤ bits.length+1
    · simp [roundPhase, phaseBits, zero, forwards, orderedCells, config, List.reverse_append,
        List.reverse_cons, List.map_append, List.append_assoc]
    · let reversed := (ripple true bits).1.reverse
      let count := phase-(bits.length+2)
      have joined : (reversed.drop count).reverse ++ (reversed.take count).reverse =
          (ripple true bits).1 := by
        rw [← List.reverse_append, List.take_append_drop]
        simp [reversed]
      simp only [roundPhase, phaseBits, if_neg zero, if_neg forwards]
      rw [ordered_behind _ _ _ _ (by simp)]
      change ((reversed.drop count).map bitCell ++ lMark :: left).reverse ++
        ((reversed.take count).reverse.map bitCell ++ rMark :: right) = _
      calc
        _ = left.reverse ++ lMark :: (((reversed.drop count).reverse ++
          (reversed.take count).reverse).map bitCell ++ rMark :: right) := by
          simp [List.reverse_append, List.reverse_cons, List.map_append, List.append_assoc]
        _ = _ := by simp [joined, List.cons_append, List.append_assoc]

theorem phaseBits_length (bits : List Bool) (phase : ℕ) :
    (phaseBits bits phase).length = bits.length := by
  unfold phaseBits
  split <;> try rfl
  split
  · rw [List.length_append, ripple_length, List.length_take, List.length_drop]
    omega
  · exact ripple_length _ _

theorem fastBits_take (width n count : ℕ) (bound : count ≤ width) :
    (fastBits width n).take count = fastBits count n := by
  induction width generalizing n count with
  | zero => simp [Nat.eq_zero_of_le_zero bound, fastBits]
  | succ width ih =>
    cases count with
    | zero => rfl
    | succ count =>
      simp only [fastBits, List.take_succ_cons]
      rw [ih (n/2) count (by omega)]

theorem ripple_fastBits_carry (width n : ℕ) :
    (ripple true (fastBits width n)).2 = decide (2^width ∣ n+1) := by
  let modulus := 2^width
  let residue := n%modulus
  have positive : 0 < modulus := Nat.two_pow_pos width
  have within : residue < modulus := Nat.mod_lt _ positive
  have carry := wordAt_carry width residue within
  rw [wordAt_eq_fastBits width residue] at carry
  change (ripple true (fastBits width (n%2^width))).2 = decide (residue+1 = modulus) at carry
  rw [fastBits_mod] at carry
  rw [carry, decide_eq_decide]
  change residue+1 = modulus ↔ modulus ∣ n+1
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod n modulus 1]
  change residue+1 = modulus ↔ (residue+1)%modulus = 0
  constructor
  · intro overflow
    rw [overflow, Nat.mod_self]
  · intro empty
    by_contra different
    have small : residue+1 < modulus := by omega
    rw [Nat.mod_eq_of_lt small] at empty
    omega

def phaseControl (width n phase : ℕ) (z : ℤ) : Option ℕ × ℤ :=
  if phase = 0 then (some (backState false), z)
  else if phase ≤ width+1 then
    (some (scanState (decide (2^(phase-1) ∣ n+1))), z+(phase : ℤ))
  else
    (some (backState (decide (2^width ∣ n+1))), z+(sweepStride width : ℤ)-(phase : ℤ))

/-- The control and head can be queried without evaluating the full
Boolean word. The divisibility test is a trailing-zero count. -/
theorem roundPhase_control (width n phase : ℕ) (z : ℤ) (left right : List (Option ℕ)) :
    let cfg := roundPhase z left (fastBits width n) right phase
    (cfg.state, (cfg.workTapes.headD default).head) = phaseControl width n phase z := by
  dsimp only
  by_cases zero : phase = 0
  · simp [roundPhase, phaseControl, zero, checkpoint, config]
  · by_cases forwards : phase ≤ width+1
    · have countBound : phase-1 ≤ width := by omega
      simp only [roundPhase, phaseControl, if_neg zero, fastBits_length, if_pos forwards,
        fastBits_take width n (phase-1) countBound, ripple_fastBits_carry, config, List.headD_cons]
      congr 1
      omega
    · simp only [roundPhase, phaseControl, if_neg zero, fastBits_length, if_neg forwards,
        ripple_fastBits_carry, behind, config, List.headD_cons]
      congr 1
      unfold sweepStride
      omega

/-- Position j is written at microstep j+2. A numerical digit query
therefore reads round n or round n+1 according to one comparison. -/
theorem phaseBits_index (width n phase j : ℕ) (inside : j < width) :
    (phaseBits (fastBits width n) phase)[j]'(by simpa [phaseBits_length]) =
      (n + if j+2 ≤ phase then 1 else 0).testBit j := by
  unfold phaseBits
  by_cases zero : phase = 0
  · subst phase
    simpa using fastBits_index width n j inside
  · by_cases forwards : phase ≤ width+1
    · simp only [if_neg zero, fastBits_length, if_pos forwards]
      let count := phase-1
      have countBound : count ≤ width := by dsimp [count]; omega
      have prefixLen : (ripple true ((fastBits width n).take count)).1.length = count := by
        rw [ripple_length, fastBits_take width n count countBound, fastBits_length]
      by_cases written : j+2 ≤ phase
      · have leftSide : j < (ripple true ((fastBits width n).take count)).1.length := by
          rw [prefixLen]; dsimp [count]; omega
        rw [List.getElem_append_left leftSide]
        simp only [if_pos written]
        have advanced : (ripple true ((fastBits width n).take count)).1 = fastBits count (n+1) := by
          rw [fastBits_take width n count countBound, ripple_fastBits]
        exact (List.getElem_of_eq advanced leftSide).trans (fastBits_index count (n+1) j (by
          dsimp [count]; omega))
      · have rightSide : (ripple true ((fastBits width n).take count)).1.length ≤ j := by
          rw [prefixLen]; dsimp [count]; omega
        rw [List.getElem_append_right rightSide, List.getElem_drop]
        have bitIndex : count + (j - (ripple true ((fastBits width n).take count)).1.length) = j := by
          rw [prefixLen]; omega
        have indexBound : count + (j - (ripple true ((fastBits width n).take count)).1.length) <
            width := by rw [bitIndex]; exact inside
        rw [fastBits_index width n _ indexBound, bitIndex]
        simp [written]
    · have written : j+2 ≤ phase := by omega
      simp only [if_neg zero, fastBits_length, if_neg forwards, if_pos written]
      have advanced := ripple_fastBits width n
      have jBound : j < (ripple true (fastBits width n)).1.length := by
        rw [ripple_length, fastBits_length]; exact inside
      exact (List.getElem_of_eq advanced jBound).trans (fastBits_index width (n+1) j inside)

/-- This work-tape query is exact at the original native microstep,
including when the head lies in the middle of the round. -/
theorem clockSample_cell (input : List ℕ) (out width time j : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) (inside : j < width)
    (early : time < overflowClock width) :
    (orderedCells (((stepOut (loop out) input)^[time])
      (checkpoint false z left (fastBits width 0) right, emitted)).1)[left.length+1+j]? =
      some (bitCell ((time/sweepStride width +
        if j+2 ≤ time%sweepStride width then 1 else 0).testBit j)) := by
  rw [run_eq_clockSample, clockSample, if_pos early]
  simp only [roundPhase_cells, List.cons_append, List.append_assoc]
  have start : left.reverse.length ≤ left.length+1+j := by
    simp only [List.length_reverse]
    omega
  rw [List.getElem?_append_right start]
  have subtract : left.length+1+j-left.reverse.length = j+1 := by
    simp; omega
  rw [subtract]
  simp only [List.getElem?_cons_succ]
  have inWord : j < ((phaseBits (fastBits width (time/sweepStride width))
      (time%sweepStride width)).map bitCell).length := by simpa [phaseBits_length] using inside
  rw [List.getElem?_append_left inWord, List.getElem?_eq_getElem inWord, List.getElem_map,
    phaseBits_index width _ _ j inside]

theorem clockSample_control (input : List ℕ) (out width time : ℕ) (z : ℤ)
    (left right : List (Option ℕ)) (emitted : List ℕ) (early : time < overflowClock width) :
    let cfg := (((stepOut (loop out) input)^[time])
      (checkpoint false z left (fastBits width 0) right, emitted)).1
    (cfg.state, (cfg.workTapes.headD default).head) =
      phaseControl width (time/sweepStride width) (time%sweepStride width) z := by
  dsimp only
  rw [run_eq_clockSample, clockSample, if_pos early]
  exact roundPhase_control width _ _ z left right

/-- Shifting the time origin to a nonzero native checkpoint retains a
single-digit query with the same within-round clock. -/
theorem clockSample_cell_of_bits (input : List ℕ) (out time j : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ))
    (emitted : List ℕ) (inside : j < bits.length)
    (early : time < sweepStride bits.length * (2^bits.length-value bits)) :
    (orderedCells (((stepOut (loop out) input)^[time])
      (checkpoint false z left bits right, emitted)).1)[left.length+1+j]? =
      some (bitCell ((time/sweepStride bits.length + value bits +
        if j+2 ≤ time%sweepStride bits.length then 1 else 0).testBit j)) := by
  have shifted := run_eq_clockSample_of_bits input out time z left bits right emitted
  rw [← run_eq_clockSample] at shifted
  rw [shifted]
  have earlier : time+sweepStride bits.length*value bits < overflowClock bits.length := by
    rw [Nat.mul_sub_left_distrib] at early
    unfold overflowClock
    omega
  have point := clockSample_cell input out bits.length
    (time+sweepStride bits.length*value bits) j z left right emitted inside earlier
  have positive : 0 < sweepStride bits.length := by simp [sweepStride]
  rw [Nat.add_mul_div_left _ _ positive, Nat.add_mul_mod_self_left] at point
  exact point

#print axioms roundPhase_cells
#print axioms roundPhase_control
#print axioms clockSample_cell
#print axioms clockSample_control
#print axioms clockSample_cell_of_bits

end PvsNP.NativeSweepVisitEffects
theorem solution (input : List ℕ) (out time j : ℕ) (z : ℤ)
    (left : List (Option ℕ)) (bits : List Bool) (right : List (Option ℕ)) (emitted : List ℕ) :
    let row := fun (state : ℕ) (readSymbol : Option ℕ) (writeSymbol : Option (Option ℕ))
      (movement : SignType) (next output : Option ℕ) =>
      ((⟨state, none, [readSymbol]⟩, ⟨.zero, [(writeSymbol, movement)], output, next⟩) : Key × Act)
    let machine : Desc := ⟨1, 3, [
      row 3 (some 2) none .pos (some 2) none,
      row 4 (some 2) none .zero none (some out),
      row 1 (some 0) none .pos (some 1) none,
      row 1 (some 1) none .pos (some 1) none,
      row 2 (some 0) (some (some 1)) .pos (some 1) none,
      row 2 (some 1) (some (some 0)) .pos (some 2) none,
      row 1 (some 3) none .neg (some 3) none,
      row 2 (some 3) none .neg (some 4) none,
      row 3 (some 0) none .neg (some 3) none,
      row 3 (some 1) none .neg (some 3) none,
      row 4 (some 0) none .neg (some 4) none,
      row 4 (some 1) none .neg (some 4) none]⟩
    let initial : SCfg := ⟨some 3, 0,
      [⟨z, left, some 2 :: bits.map (fun b => some (if b then 1 else 0)) ++ some 3 :: right⟩]⟩
    let value := bits.foldr (fun b rest => b.toNat + 2*rest) 0
    let stride := 2*(bits.length+1)
    let cfg := ((stepOut machine input)^[time] (initial, emitted)).1
    let tape := cfg.workTapes.headD default
    j < bits.length → time < stride*(2^bits.length-value) →
      (tape.left.reverse ++ tape.right)[left.length+1+j]? =
        some (some (if (time/stride+value+(if j+2 ≤ time%stride then 1 else 0)).testBit j then 1 else 0)) := by
  have foldValue (word : List Bool) :
      word.foldr (fun b rest => b.toNat+2*rest) 0 = PvsNP.NativeSweepVisitEffects.value word := by
    induction word with
    | nil => rfl
    | cons b word ih =>
      simp only [List.foldr_cons, PvsNP.NativeSweepVisitEffects.value, ih]
  dsimp only
  rw [foldValue bits]
  intro inside early
  exact PvsNP.NativeSweepVisitEffects.clockSample_cell_of_bits input out time j z left bits right
    emitted inside early

#print axioms solution
