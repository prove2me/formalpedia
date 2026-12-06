-- Prove2me | solution 1 for PvsNP.marker_division_loop_exact_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T02:04:44.123564+00:00
-- url     : https://prove2.me/submissions/3a1d7c3a-1db6-4682-8bb3-ffc489bd09b2

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.MarkerStackCounterBudgets

open Function

/-- A transfer decrements the source and increments the destination on the
same tick. At an empty source the transfer remains stationary. -/
def transfer (counters : ℕ × ℕ) : ℕ × ℕ :=
  if counters.1 = 0 then counters else (counters.1 - 1, counters.2 + 1)

theorem transfer_exact (ticks source destination : ℕ) (fits : ticks ≤ source) :
    transfer^[ticks] (source, destination) = (source - ticks, destination + ticks) := by
  induction ticks with
  | zero => simp
  | succ ticks ih =>
    rw [Function.iterate_succ_apply', ih (by omega), transfer]
    have remaining : source - ticks ≠ 0 := by omega
    simp only [remaining, ↓reduceIte, Prod.mk.injEq]
    omega

/-- An iteration takes one tick to consume a source unit and start a burst.
The controller then moves the destination head right once per burst tick. -/
structure ScaleState where
  source : ℕ
  destination : ℕ
  burstLeft : ℕ

def scaleStep (base : ℕ) (state : ScaleState) : ScaleState :=
  if state.burstLeft = 0 then
    if state.source = 0 then state else ⟨state.source - 1, state.destination, base⟩
  else ⟨state.source, state.destination + 1, state.burstLeft - 1⟩

theorem scale_burst_exact (base ticks source destination burst : ℕ) (fits : ticks ≤ burst) :
    (scaleStep base)^[ticks] ⟨source, destination, burst⟩ =
      ⟨source, destination + ticks, burst - ticks⟩ := by
  induction ticks with
  | zero => simp
  | succ ticks ih =>
    rw [Function.iterate_succ_apply', ih (by omega), scaleStep]
    have remaining : burst - ticks ≠ 0 := by omega
    simp [remaining, Nat.sub_sub, Nat.add_assoc]

theorem scale_full_cycles (base cycles source destination : ℕ) (fits : cycles ≤ source) :
    (scaleStep base)^[cycles * (base + 1)] ⟨source, destination, 0⟩ =
      ⟨source - cycles, destination + cycles * base, 0⟩ := by
  induction cycles with
  | zero => simp
  | succ cycles ih =>
    rw [Nat.succ_mul, Nat.add_comm (cycles * (base + 1)), Function.iterate_add_apply,
      ih (by omega), Function.iterate_succ_apply, scaleStep]
    have remaining : source - cycles ≠ 0 := by omega
    simp only [remaining, ↓reduceIte]
    rw [scale_burst_exact base base _ _ base le_rfl, Nat.sub_self]
    simp [Nat.sub_sub, Nat.succ_mul, Nat.add_assoc]

theorem scale_partial_cycle (base cycles burstTicks source destination : ℕ)
    (hasSource : cycles < source) (fits : burstTicks ≤ base) :
    (scaleStep base)^[cycles * (base + 1) + (burstTicks + 1)] ⟨source, destination, 0⟩ =
      ⟨source - cycles - 1, destination + cycles * base + burstTicks, base - burstTicks⟩ := by
  rw [Nat.add_comm (cycles * (base + 1)), Function.iterate_add_apply,
    scale_full_cycles base cycles source destination hasSource.le, Function.iterate_succ_apply,
    scaleStep]
  have remaining : source - cycles ≠ 0 := by omega
  simp only [remaining, ↓reduceIte]
  rw [scale_burst_exact _ _ _ _ _ fits]

theorem scale_nonterminal_before (base ticks source destination : ℕ)
    (before : ticks < source * (base + 1)) :
    let current := (scaleStep base)^[ticks] ⟨source, destination, 0⟩
    current.source ≠ 0 ∨ current.burstLeft ≠ 0 := by
  let cycles := ticks / (base + 1)
  let extra := ticks % (base + 1)
  have cyclesFit : cycles < source := (Nat.div_lt_iff_lt_mul (by omega)).2 before
  have extraFit : extra < base + 1 := Nat.mod_lt _ (by omega)
  have split : cycles * (base + 1) + extra = ticks := by
    simpa [cycles, extra, Nat.mul_comm (ticks / (base + 1))] using
      Nat.div_add_mod ticks (base + 1)
  dsimp only
  rw [← split]
  by_cases boundary : extra = 0
  · rw [boundary, Nat.add_zero, scale_full_cycles _ _ _ _ cyclesFit.le]
    exact Or.inl (Nat.ne_of_gt (Nat.sub_pos_of_lt cyclesFit))
  · obtain ⟨burstTicks, remaining⟩ : ∃ b, extra = b + 1 := ⟨extra - 1, by omega⟩
    have burstStillActive : burstTicks < base := by
      have nextBound : burstTicks + 1 < base + 1 := by
        rwa [← remaining]
      exact Nat.lt_of_succ_lt_succ nextBound
    rw [remaining, scale_partial_cycle _ _ _ _ _ cyclesFit burstStillActive.le]
    exact Or.inr (Nat.ne_of_gt (Nat.sub_pos_of_lt burstStillActive))

/-- Here residue is stored in finite control: it takes only base distinct
values throughout a division run. The quotient head moves on a carry. -/
@[ext] structure DivisionState where
  source : ℕ
  quotient : ℕ
  residue : ℕ

def divisionStep (base : ℕ) (state : DivisionState) : DivisionState :=
  if state.source = 0 then state
  else if state.residue + 1 = base then ⟨state.source - 1, state.quotient + 1, 0⟩
  else ⟨state.source - 1, state.quotient, state.residue + 1⟩

theorem division_prefix_invariant (base ticks : ℕ) (initial : DivisionState)
    (fits : ticks ≤ initial.source) (residueFits : initial.residue < base) :
    let final := (divisionStep base)^[ticks] initial
    final.source = initial.source - ticks ∧ final.residue < base ∧
      base * final.quotient + final.residue =
        base * initial.quotient + initial.residue + ticks := by
  induction ticks with
  | zero => simp [residueFits]
  | succ ticks ih =>
    have before := ih (by omega)
    rw [Function.iterate_succ_apply']
    let mid := (divisionStep base)^[ticks] initial
    change mid.source = initial.source - ticks ∧ _ at before
    have hasSource : mid.source ≠ 0 := by omega
    have room : mid.residue < base := before.2.1
    have exactValue : base * mid.quotient + mid.residue =
        base * initial.quotient + initial.residue + ticks := before.2.2
    change (divisionStep base mid).source = initial.source - (ticks + 1) ∧ _
    rw [divisionStep, if_neg hasSource]
    by_cases carry : mid.residue + 1 = base
    · rw [if_pos carry]
      simp only [Nat.mul_succ, Nat.add_zero]
      omega
    · rw [if_neg carry]
      simp only
      omega

/-- Every possible stopping time up to exhaustion gives the exact quotient
and remainder of the number of consumed units. -/
theorem division_exact (base ticks source : ℕ) (positive : 0 < base) (fits : ticks ≤ source) :
    (divisionStep base)^[ticks] ⟨source, 0, 0⟩ =
      ⟨source - ticks, ticks / base, ticks % base⟩ := by
  let final := (divisionStep base)^[ticks] ⟨source, 0, 0⟩
  have invariant : final.source = source - ticks ∧ final.residue < base ∧
      base * final.quotient + final.residue = ticks := by
    simpa only [Nat.mul_zero, Nat.zero_add] using
      division_prefix_invariant base ticks ⟨source, 0, 0⟩ fits positive
  have quotient : ticks / base = final.quotient := by
    conv_lhs => rw [← invariant.2.2, Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt invariant.2.1, Nat.zero_add]
  have residue : ticks % base = final.residue := by
    conv_lhs => rw [← invariant.2.2, Nat.add_comm]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt invariant.2.1]
  exact DivisionState.ext invariant.1 quotient.symm residue.symm

theorem increment_exact (ticks start : ℕ) :
    (fun x : ℕ => x + 1)^[ticks] start = start + ticks := by
  induction ticks with
  | zero => simp
  | succ ticks ih => rw [Function.iterate_succ_apply', ih, Nat.add_assoc]

/-- The push macro runs a scale pass, transfers the scaled counter back
from scratch, and increments once per digit unit. -/
def pushResult (base code digit : ℕ) : ℕ × ℕ :=
  let scaled := (scaleStep base)^[code * (base + 1)] ⟨code, 0, 0⟩
  let copied := transfer^[code * base] (scaled.destination, scaled.source)
  ((fun x : ℕ => x + 1)^[digit] copied.2, copied.1)

def pushTicks (base code digit : ℕ) : ℕ :=
  code * (base + 1) + code * base + digit

theorem push_result (base code digit : ℕ) : pushResult base code digit = (digit + base * code, 0) := by
  unfold pushResult
  rw [scale_full_cycles base code code 0 le_rfl]
  simp only [Nat.sub_self, Nat.zero_add]
  rw [transfer_exact _ _ _ le_rfl, increment_exact]
  simp [Nat.mul_comm, Nat.add_comm]

/-- The pop macro consumes the stack counter in the finite residue loop
and transfers the quotient back from scratch. -/
def popResult (base code : ℕ) : ℕ × ℕ × ℕ :=
  let divided := (divisionStep base)^[code] ⟨code, 0, 0⟩
  let copied := transfer^[code / base] (divided.quotient, divided.source)
  (copied.2, divided.residue, copied.1)

def popTicks (base code : ℕ) : ℕ := code + code / base

theorem pop_result (base code : ℕ) (positive : 0 < base) :
    popResult base code = (code / base, code % base, 0) := by
  unfold popResult
  rw [division_exact base code code positive le_rfl]
  simp only [Nat.sub_self]
  rw [transfer_exact _ _ _ le_rfl]
  simp

theorem pop_after_push (base code digit : ℕ) (digitFits : digit < base) :
    popResult base (pushResult base code digit).1 = (code, digit, 0) := by
  rw [push_result, pop_result _ _ (by omega)]
  simp only [Nat.add_mul_div_left _ _ (show 0 < base by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt digitFits, Nat.mod_eq_of_lt digitFits, Nat.zero_add]

/-- A nonzero stack symbol can never be mistaken for an empty stack. -/
theorem pushed_positive (base code digit : ℕ) (nonzero : 0 < digit) :
    0 < (pushResult base code digit).1 := by
  rw [push_result]
  exact Nat.lt_of_lt_of_le nonzero (Nat.le_add_right _ _)

/-- This counts data ticks. A controller pays only fixed additional
branches and zero checks per macro invocation. -/
theorem stack_macro_tick_budget (base code digit width : ℕ)
    (codeFits : code < base ^ width) (digitFits : digit < base) :
    pushTicks base code digit < (base + 1 + base) * base ^ width + base ∧
    popTicks base code < 2 * base ^ width := by
  constructor
  · unfold pushTicks
    rw [Nat.mul_comm (base + 1 + base), Nat.mul_add (base ^ width) (base + 1) base]
    have first := Nat.mul_le_mul_right (base + 1) codeFits.le
    have second := Nat.mul_le_mul_right base codeFits.le
    omega
  · unfold popTicks
    have quotient := Nat.div_le_self code base
    omega

end PvsNP.MarkerStackCounterBudgets

theorem solution (base ticks source : ℕ) (positive : 0 < base) (fits : ticks ≤ source) :
    let step := fun (c : ℕ × ℕ × ℕ) =>
      if c.1 = 0 then c
      else if c.2.2 + 1 = base then (c.1 - 1, c.2.1 + 1, 0)
      else (c.1 - 1, c.2.1, c.2.2 + 1)
    Nat.iterate step ticks (source, 0, 0) =
      (source - ticks, ticks / base, ticks % base) := by
  intro step
  let image : PvsNP.MarkerStackCounterBudgets.DivisionState → ℕ × ℕ × ℕ :=
    fun c => (c.source, c.quotient, c.residue)
  have step_agrees (c : PvsNP.MarkerStackCounterBudgets.DivisionState) :
      step (image c) = image (PvsNP.MarkerStackCounterBudgets.divisionStep base c) := by
    dsimp [step, image, PvsNP.MarkerStackCounterBudgets.divisionStep]
    split_ifs <;> rfl
  have iteration (t : ℕ) (c : PvsNP.MarkerStackCounterBudgets.DivisionState) :
      Nat.iterate step t (image c) =
        image (Nat.iterate (PvsNP.MarkerStackCounterBudgets.divisionStep base) t c) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_agrees]
  change Nat.iterate step ticks (image ⟨source, 0, 0⟩) = _
  rw [iteration, PvsNP.MarkerStackCounterBudgets.division_exact base ticks source positive fits]
