-- Prove2me | solution 1 for PvsNP.native_visit_effect_certificate_endpoint_iff
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:22:39.199704+00:00
-- url     : https://prove2.me/submissions/d21b1988-b1e0-4537-9dae-e15a5a494ba7

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

namespace PvsNP.TapeSummary
open Turing.MultiTapeTM.Universal

/-- The diagonal only tests whether the emitted word is exactly [1]. -/
inductive OutputMark where
  | empty
  | one
  | other
  deriving DecidableEq

/-- Append a possibly absent emitted symbol to the output summary. -/
def OutputMark.emit (mark : OutputMark) : Option ℕ → OutputMark
  | none => mark
  | some a => if mark = .empty ∧ a = 1 then .one else .other

def markOutput : List ℕ → OutputMark
  | [] => .empty
  | [a] => if a = 1 then .one else .other
  | _ :: _ :: _ => .other

theorem emit_markOutput (xs : List ℕ) (a : Option ℕ) :
    (markOutput xs).emit a = markOutput (xs ++ a.toList) := by
  cases a with
  | none => simp [OutputMark.emit]
  | some a =>
    match xs with
    | [] => simp [markOutput, OutputMark.emit]
    | x :: [] =>
      by_cases hx : x = 1 <;> simp [markOutput, OutputMark.emit, hx]
    | x :: y :: xs => simp [markOutput, OutputMark.emit]

theorem markOutput_one_iff (xs : List ℕ) : markOutput xs = .one ↔ xs = [1] := by
  match xs with
  | [] => simp [markOutput]
  | x :: [] => by_cases hx : x = 1 <;> simp [markOutput, hx]
  | x :: y :: xs => simp [markOutput]

/-- Track the exact work configuration and a three-valued output summary. -/
def advance (d : Desc) (x : List ℕ) (c : SCfg × OutputMark) : SCfg × OutputMark :=
  let s := step d x c.1
  (s.1, c.2.emit s.2)

def summarize (c : SCfg × List ℕ) : SCfg × OutputMark := (c.1, markOutput c.2)

theorem summarize_stepOut (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) :
    summarize (stepOut d x c) = advance d x (summarize c) := by
  simp [summarize, stepOut, advance, emit_markOutput]

theorem summarize_iterate (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) (t : ℕ) :
    summarize ((stepOut d x)^[t] c) = (advance d x)^[t] (summarize c) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', summarize_stepOut, ih, Function.iterate_succ_apply']

theorem simulate_match_iff (d : Desc) (x : List ℕ) (t : ℕ) :
    simulate d x t = ([1], true) ↔
      let c := (advance d x)^[t] (init d, OutputMark.empty)
      c.2 = .one ∧ c.1.state.isNone = true := by
  let c := (stepOut d x)^[t] (init d, [])
  change (c.2, c.1.state.isNone) = ([1], true) ↔ _
  have h : summarize c = (advance d x)^[t] (init d, OutputMark.empty) :=
    summarize_iterate d x _ _
  rw [← h]
  simp only [Prod.mk.injEq, summarize, markOutput_one_iff]
end PvsNP.TapeSummary

namespace PvsNP.DescStackMicrosteps
open Turing.MultiTapeTM.Universal
abbrev TapeAction := Option (Option ℕ) × SignType
private def blankTape : Tape := ⟨0, [], []⟩

def tapeAt (ts : List Tape) (i : ℕ) : Tape := ts[i]?.getD blankTape

def actAt (as : List TapeAction) (i : ℕ) : TapeAction := as[i]?.getD (none, .zero)

theorem applyTapes_length (ts : List Tape) (as : List TapeAction) :
    (applyTapes ts as).length = ts.length := by
  induction ts generalizing as with
  | nil => rfl
  | cons t ts ih =>
    cases as with
    | nil => rfl
    | cons a as => simp [applyTapes, ih]

theorem tapeAt_applyTapes (ts : List Tape) (as : List TapeAction) (i : ℕ)
    (hi : i < ts.length) :
    tapeAt (applyTapes ts as) i = (tapeAt ts i).apply (actAt as i) := by
  induction i generalizing ts as with
  | zero =>
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      cases as with
      | nil => rfl
      | cons a as => rfl
  | succ i ih =>
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      cases as with
      | nil => rfl
      | cons a as =>
        exact ih ts as (Nat.lt_of_succ_lt_succ hi)

theorem work_read_list {n : ℕ} (ts : List Tape) (h : ts.length = n) :
    List.ofFn (fun i : Fin n => (tapeAt ts i.val).read) = ts.map Tape.read := by
  subst n
  have hl : List.ofFn (fun i : Fin ts.length => tapeAt ts i.val) = ts := by
    have hfun : (fun i : Fin ts.length => tapeAt ts i.val) = fun i => ts[i.val]'i.isLt := by
      funext i
      simp [tapeAt]
    rw [hfun]
    exact List.ofFn_getElem
  exact (List.map_ofFn (g := Tape.read)).symm.trans (congrArg (List.map Tape.read) hl)

/-- A missing row halts without altering input position, work tapes or
output. An already halted state also stutters. -/
private def stopAct : Act := ⟨.zero, [], none, none⟩

def selectAct (d : Desc) (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) : Act :=
  match state with
  | none => stopAct
  | some q =>
    match d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none => stopAct
    | some row => row.2

theorem step_eq_selectAct (d : Desc) (x : List ℕ) (c : SCfg) :
    let a := selectAct d c.state (inputSymbol x c.inputPos) (c.workTapes.map Tape.read)
    step d x c = (a.apply x c, a.output) := by
  obtain ⟨st, ip, ts⟩ := c
  cases st with
  | none =>
    cases ts <;> rfl
  | some q =>
    change (match d.table.find? (·.1 = ⟨q, inputSymbol x ip, ts.map Tape.read⟩) with
      | none => (SCfg.mk none ip ts, none)
      | some row => (row.2.apply x ⟨some q, ip, ts⟩, row.2.output)) = _
    unfold selectAct
    dsimp only
    cases h : d.table.find? (·.1 = ⟨q, inputSymbol x ip, ts.map Tape.read⟩) with
    | none => cases ts <;> rfl
    | some row => rfl
end PvsNP.DescStackMicrosteps

namespace PvsNP.AddressTapeReplay

open PvsNP.DescStackMicrosteps

/-- The infinite blank-extended contents of the zipper, at a signed absolute address. -/
def cell (t : Tape) (p : ℤ) : Option ℕ :=
  if t.head ≤ p then t.right[(p - t.head).toNat]?.getD none
  else t.left[(t.head - p - 1).toNat]?.getD none

@[simp] theorem cell_right (t : Tape) (i : ℕ) :
    cell t (t.head + i) = t.right[i]?.getD none := by
  have h : t.head ≤ t.head + (i : ℤ) := by omega
  have h' : (t.head + (i : ℤ) - t.head).toNat = i := by omega
  rw [cell, if_pos h, h']

@[simp] theorem cell_left (t : Tape) (i : ℕ) :
    cell t (t.head - (i : ℤ) - 1) = t.left[i]?.getD none := by
  have h : ¬ t.head ≤ t.head - (i : ℤ) - 1 := by omega
  have h' : (t.head - (t.head - (i : ℤ) - 1) - 1).toNat = i := by omega
  rw [cell, if_neg h, h']

theorem read_eq_cell (t : Tape) : t.read = cell t t.head := by
  cases h : t.right <;> simp [cell, Tape.read, h]

private theorem lookup_tail (l : List (Option ℕ)) (i : ℕ) :
    l.tail[i]?.getD none = l[i+1]?.getD none := by
  cases l <;> simp

private theorem lookup_head (l : List (Option ℕ)) :
    l[0]?.getD none = l.headD none := by
  cases l <;> rfl

private theorem coordinates (h p : ℤ) :
    (∃ i : ℕ, p = h + (i : ℤ)) ∨ (∃ i : ℕ, p = h - (i : ℤ) - 1) := by
  by_cases side : h ≤ p
  · exact Or.inl ⟨(p-h).toNat, by omega⟩
  · exact Or.inr ⟨(h-p-1).toNat, by omega⟩

/-- Moving the head changes the zipper representation but preserves the entire
blank-extended tape, including at the newly exposed edges. -/
theorem cell_move (t : Tape) (m : SignType) (p : ℤ) :
    cell (t.move m) p = cell t p := by
  cases m with
  | zero => rfl
  | pos =>
    rcases coordinates (t.head+1) p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have p' : t.head + 1 + (i : ℤ) = t.head + ((i+1 : ℕ) : ℤ) := by omega
      calc
        cell (t.move .pos) (t.head + 1 + i) = t.right.tail[i]?.getD none :=
          cell_right (t.move .pos) i
        _ = t.right[i+1]?.getD none := lookup_tail _ _
        _ = cell t (t.head + 1 + i) := by rw [p',cell_right]
    · cases i with
      | zero =>
        have p' : t.head + 1 - (↑(0 : ℕ) : ℤ) - 1 = t.head := by omega
        calc
          cell (t.move .pos) (t.head + 1 - (↑(0 : ℕ) : ℤ) - 1) = t.read :=
            cell_left (t.move .pos) 0
          _ = cell t (t.head + 1 - (↑(0 : ℕ) : ℤ) - 1) := by rw [p',read_eq_cell]
      | succ i =>
        have p' : t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1 = t.head - i - 1 := by omega
        calc
          cell (t.move .pos) (t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1) =
              t.left[i]?.getD none := cell_left (t.move .pos) (i+1)
          _ = cell t (t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1) := by rw [p',cell_left]
  | neg =>
    rcases coordinates (t.head-1) p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · cases i with
      | zero =>
        have p' : t.head - 1 + (↑(0 : ℕ) : ℤ) = t.head - (↑(0 : ℕ) : ℤ) - 1 := by omega
        calc
          cell (t.move .neg) (t.head - 1 + (↑(0 : ℕ) : ℤ)) = t.left.headD none :=
            cell_right (t.move .neg) 0
          _ = cell t (t.head - 1 + (↑(0 : ℕ) : ℤ)) := by rw [p', cell_left,lookup_head]
      | succ i =>
        have p' : t.head - 1 + (↑(i+1 : ℕ) : ℤ) = t.head + i := by omega
        calc
          cell (t.move .neg) (t.head - 1 + (↑(i+1 : ℕ) : ℤ)) =
              t.right[i]?.getD none := cell_right (t.move .neg) (i+1)
          _ = cell t (t.head - 1 + (↑(i+1 : ℕ) : ℤ)) := by rw [p',cell_right]
    · have p' : t.head - 1 - (i : ℤ) - 1 = t.head - (↑(i+1 : ℕ) : ℤ) - 1 := by omega
      calc
        cell (t.move .neg) (t.head - 1 - (i : ℤ) - 1) = t.left.tail[i]?.getD none :=
          cell_left (t.move .neg) i
        _ = t.left[i+1]?.getD none := lookup_tail _ _
        _ = cell t (t.head - 1 - (i : ℤ) - 1) := by rw [p',cell_left]

theorem cell_write (t : Tape) (v : Option ℕ) (p : ℤ) :
    cell (t.write v) p = if p = t.head then v else cell t p := by
  rcases coordinates t.head p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases i with
    | zero =>
      have h : t.head + (↑(0 : ℕ) : ℤ) = t.head := by omega
      rw [if_pos h]
      exact cell_right (t.write v) 0
    | succ i =>
      have h : t.head + (↑(i+1 : ℕ) : ℤ) ≠ t.head := by omega
      rw [if_neg h, cell_right]
      calc
        cell (t.write v) (t.head + (↑(i+1 : ℕ) : ℤ)) = t.right.tail[i]?.getD none :=
          cell_right (t.write v) (i+1)
        _ = _ := lookup_tail _ _
  · have h : t.head - (i : ℤ) - 1 ≠ t.head := by omega
    rw [if_neg h, cell_left]
    exact cell_left (t.write v) i

theorem cell_apply (t : Tape) (a : TapeAction) (p : ℤ) :
    cell (t.apply a) p = if p = t.head then a.1.getD (cell t p) else cell t p := by
  obtain ⟨wr,m⟩ := a
  rw [Tape.apply, cell_move]
  cases wr with
  | none => simp
  | some v => exact cell_write t v p

abbrev blank : Tape := ⟨0,[],[]⟩

end PvsNP.AddressTapeReplay

namespace PvsNP.InputSafety
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps PvsNP.TapeSummary
private theorem advance_work_length (d : Desc) (x : List ℕ) (c : SCfg × OutputMark) :
    (advance d x c).1.workTapes.length = c.1.workTapes.length := by
  unfold advance
  rw [step_eq_selectAct]
  exact applyTapes_length _ _

abbrev nativeRun (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × OutputMark :=
  (advance d x)^[t] (init d,.empty)

theorem nativeRun_tapes (d : Desc) (x : List ℕ) (t : ℕ) :
    (nativeRun d x t).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [nativeRun,init]
  | succ t ih =>
    unfold nativeRun
    rw [Function.iterate_succ_apply',advance_work_length]
    exact ih

end PvsNP.InputSafety

namespace PvsNP.AddressTraceCriterion
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps
def displacement : SignType → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

theorem head_apply (tape : Tape) (action : TapeAction) :
    (tape.apply action).head = tape.head + displacement action.2 := by
  rcases action with ⟨wr,m⟩
  cases wr <;> cases m <;>
    simp [Tape.apply,Tape.move,Tape.write,displacement,sub_eq_add_neg]
end PvsNP.AddressTraceCriterion

namespace PvsNP.NativeVisitEffects

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.TapeSummary PvsNP.AddressTapeReplay PvsNP.InputSafety
open PvsNP.AddressTraceCriterion (displacement head_apply)

abbrev Symbol := Option ℕ

/-- A cell keeps its value through times when the work head is elsewhere. -/
def replay (head : ℕ → ℤ) (effect : ℕ → Symbol → Symbol) (address : ℤ)
    (initial : Symbol) (time : ℕ) : Symbol :=
  (List.range time).foldl (fun value step =>
    if address = head step then effect step value else value) initial

@[simp] theorem replay_zero (head : ℕ → ℤ) (effect : ℕ → Symbol → Symbol)
    (address : ℤ) (initial : Symbol) :
    replay head effect address initial 0 = initial := rfl

theorem replay_succ (head : ℕ → ℤ) (effect : ℕ → Symbol → Symbol)
    (address : ℤ) (initial : Symbol) (time : ℕ) :
    replay head effect address initial (time + 1) =
      if address = head time then effect time (replay head effect address initial time)
      else replay head effect address initial time := by
  simp [replay, List.range_succ, List.foldl_append]

/-- A planned unary map need only agree with the physical write on the symbol
actually scanned. Chronological replay recovers the entire native tape. -/
theorem tape_eq_ordered_local_maps (tape : ℕ → Tape) (action : ℕ → TapeAction)
    (effect : ℕ → Symbol → Symbol)
    (advanceTape : ∀ time, tape (time + 1) = (tape time).apply (action time))
    (agree : ∀ time, effect time (tape time).read = (action time).1.getD (tape time).read)
    (address : ℤ) (time : ℕ) :
    cell (tape time) address =
      replay (fun step => (tape step).head) effect address (cell (tape 0) address) time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [advanceTape, cell_apply, replay_succ, ← ih]
    by_cases atHead : address = (tape time).head
    · rw [if_pos atHead, if_pos atHead, atHead, ← read_eq_cell]
      exact (agree time).symm
    · rw [if_neg atHead, if_neg atHead]


/-- A tagged tape cell equals its initial value plus the local deltas at
strictly earlier visits. The planned delta only needs to match the actual
write on the old symbol at the scanned address. -/
theorem tagged_cell_eq_sum_of_deltas {R : Type*} [AddCommGroup R]
    (tag : Symbol → R) (tape : ℕ → Tape) (action : ℕ → TapeAction) (delta : ℕ → R)
    (advanceTape : ∀ time, tape (time + 1) = (tape time).apply (action time))
    (agree : ∀ time, tag ((action time).1.getD (tape time).read) =
      tag (tape time).read + delta time)
    (address : ℤ) (time : ℕ) :
    tag (cell (tape time) address) = tag (cell (tape 0) address) +
      ∑ step ∈ Finset.range time,
        if address = (tape step).head then delta step else 0 := by
  induction time with
  | zero => simp
  | succ time ih =>
    rw [advanceTape, cell_apply, Finset.sum_range_succ, ← add_assoc, ← ih]
    by_cases atHead : address = (tape time).head
    · rw [if_pos atHead, if_pos atHead, atHead, ← read_eq_cell]
      exact agree time
    · rw [if_neg atHead, if_neg atHead, add_zero]

/-- Every native run has an additive description at each cell, by subtracting
the old tag from the physically written one. The size of a program producing
these deltas is a separate property. -/
theorem tagged_cell_eq_native_write_differences {R : Type*} [AddCommGroup R]
    (tag : Symbol → R) (tape : ℕ → Tape) (action : ℕ → TapeAction)
    (advanceTape : ∀ time, tape (time + 1) = (tape time).apply (action time))
    (address : ℤ) (time : ℕ) :
    tag (cell (tape time) address) = tag (cell (tape 0) address) +
      ∑ step ∈ Finset.range time, if address = (tape step).head then
        tag ((action step).1.getD (tape step).read) - tag (tape step).read else 0 := by
  apply tagged_cell_eq_sum_of_deltas tag tape action _ advanceTape
  intro step
  rw [add_comm, sub_add_cancel]


structure Transcript (d : Desc) where
  state : ℕ → Option ℕ
  input : ℕ → ℕ
  mark : ℕ → OutputMark
  head : Fin d.tapes → ℕ → ℤ
  effect : Fin d.tapes → ℕ → Symbol → Symbol

def Transcript.contents {d : Desc} (tr : Transcript d) (k : Fin d.tapes)
    (address : ℤ) (time : ℕ) : Symbol :=
  replay (tr.head k) (tr.effect k) address none time

def Transcript.reads {d : Desc} (tr : Transcript d) (time : ℕ) : List Symbol :=
  List.ofFn fun k => tr.contents k (tr.head k time) time

def Transcript.action {d : Desc} (x : List ℕ) (tr : Transcript d) (time : ℕ) : Act :=
  selectAct d (tr.state time) (inputSymbol x (tr.input time)) (tr.reads time)

def Transcript.tapeAction {d : Desc} (x : List ℕ) (tr : Transcript d)
    (k : Fin d.tapes) (time : ℕ) : TapeAction :=
  actAt (tr.action x time).workTapes k.val

structure Checks (d : Desc) (x : List ℕ) (T : ℕ) (tr : Transcript d) : Prop where
  startState : tr.state 0 = some d.q₀
  startInput : tr.input 0 = 1
  startMark : tr.mark 0 = .empty
  startHeads : ∀ k, tr.head k 0 = 0
  write : ∀ time < T, ∀ k,
    let scanned := tr.contents k (tr.head k time) time
    tr.effect k time scanned = (tr.tapeAction x k time).1.getD scanned
  nextState : ∀ time < T, tr.state (time + 1) = (tr.action x time).state
  nextInput : ∀ time < T, tr.input (time + 1) =
    moveInput (tr.input time) (inputSymbol x (tr.input time)) (tr.action x time).inputTape
  nextMark : ∀ time < T, tr.mark (time + 1) = (tr.mark time).emit (tr.action x time).output
  nextHeads : ∀ time < T, ∀ k, tr.head k (time + 1) =
    tr.head k time + displacement (tr.tapeAction x k time).2

private def runAction (d : Desc) (x : List ℕ) (time : ℕ) : Act :=
  let cur := nativeRun d x time
  selectAct d cur.1.state (inputSymbol x cur.1.inputPos) (cur.1.workTapes.map Tape.read)

def runTape (d : Desc) (x : List ℕ) (k : Fin d.tapes) (time : ℕ) : Tape :=
  tapeAt (nativeRun d x time).1.workTapes k.val

private theorem runStep (d : Desc) (x : List ℕ) (time : ℕ) :
    nativeRun d x (time + 1) =
      ((runAction d x time).apply x (nativeRun d x time).1,
        (nativeRun d x time).2.emit (runAction d x time).output) := by
  unfold runAction
  dsimp only
  conv_lhs => unfold nativeRun; rw [Function.iterate_succ_apply']; unfold advance
  rw [step_eq_selectAct]
  rfl

private theorem tapeStep (d : Desc) (x : List ℕ) (k : Fin d.tapes) (time : ℕ) :
    runTape d x k (time + 1) =
      (runTape d x k time).apply (actAt (runAction d x time).workTapes k.val) := by
  unfold runTape
  rw [runStep]
  apply tapeAt_applyTapes
  rw [nativeRun_tapes]
  exact k.isLt

private theorem tapeStart (d : Desc) (x : List ℕ) (k : Fin d.tapes) :
    runTape d x k 0 = blank := by
  change tapeAt (List.replicate d.tapes blank) k.val = blank
  simp [tapeAt, k.isLt]

private theorem startCell (d : Desc) (x : List ℕ) (k : Fin d.tapes) (address : ℤ) :
    cell (runTape d x k 0) address = none := by
  rw [tapeStart]
  simp [cell]

private theorem reads_agree {d : Desc} {x : List ℕ} (tr : Transcript d) (time : ℕ)
    (head : ∀ k, tr.head k time = (runTape d x k time).head)
    (contents : ∀ k address, tr.contents k address time = cell (runTape d x k time) address) :
    tr.reads time = (nativeRun d x time).1.workTapes.map Tape.read := by
  rw [← work_read_list _ (nativeRun_tapes d x time)]
  unfold Transcript.reads
  congr 1
  funext k
  rw [contents, head, ← read_eq_cell]
  rfl

/-- The check determines the true state, input head, output marker, work
heads and all work cells at every covered time. -/
theorem checks_sound {d : Desc} {x : List ℕ} {T : ℕ} {tr : Transcript d}
    (checks : Checks d x T tr) (time : ℕ) (bound : time ≤ T) :
    tr.state time = (nativeRun d x time).1.state ∧
    tr.input time = (nativeRun d x time).1.inputPos ∧
    tr.mark time = (nativeRun d x time).2 ∧
    (∀ k, tr.head k time = (runTape d x k time).head) ∧
    ∀ k address, tr.contents k address time = cell (runTape d x k time) address := by
  induction time with
  | zero =>
    refine ⟨checks.startState, checks.startInput, checks.startMark, ?_, ?_⟩
    · intro k
      rw [checks.startHeads, tapeStart]
    · intro k address
      exact (startCell d x k address).symm
  | succ time ih =>
    have before : time < T := by omega
    obtain ⟨state, input, mark, head, contents⟩ := ih before.le
    have action : tr.action x time = runAction d x time := by
      unfold Transcript.action runAction
      rw [state, input, reads_agree tr time head contents]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [checks.nextState time before, action, runStep]
      rfl
    · rw [checks.nextInput time before, action, input, runStep]
      rfl
    · rw [checks.nextMark time before, action, mark, runStep]
    · intro k
      rw [checks.nextHeads time before, Transcript.tapeAction, action, tapeStep, head_apply, head]
    · intro k address
      unfold Transcript.contents
      rw [replay_succ, tapeStep, cell_apply, ← head]
      change (if address = tr.head k time then tr.effect k time (tr.contents k address time)
        else tr.contents k address time) = _
      by_cases atHead : address = tr.head k time
      · rw [if_pos atHead, if_pos atHead, atHead]
        have write := checks.write time before k
        dsimp only at write
        rw [write, Transcript.tapeAction, action, contents]
      · rw [if_neg atHead, if_neg atHead, contents]

def honest (d : Desc) (x : List ℕ) : Transcript d where
  state time := (nativeRun d x time).1.state
  input time := (nativeRun d x time).1.inputPos
  mark time := (nativeRun d x time).2
  head k time := (runTape d x k time).head
  effect k time value := (actAt (runAction d x time).workTapes k.val).1.getD value

theorem honest_checks (d : Desc) (x : List ℕ) (T : ℕ) : Checks d x T (honest d x) := by
  have contents (time : ℕ) (k : Fin d.tapes) (address : ℤ) :
      (honest d x).contents k address time = cell (runTape d x k time) address := by
    have h := tape_eq_ordered_local_maps (runTape d x k)
      (fun s => actAt (runAction d x s).workTapes k.val) ((honest d x).effect k)
      (tapeStep d x k) (fun _ => rfl) address time
    rw [startCell] at h
    exact h.symm
  have sameAction (time : ℕ) : (honest d x).action x time = runAction d x time := by
    unfold Transcript.action runAction
    rw [reads_agree (honest d x) time (fun _ => rfl) (contents time)]
    rfl
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change (runTape d x k 0).head = 0
    rw [tapeStart]
  · intro time _ k
    dsimp only [Transcript.tapeAction]
    rw [sameAction]
    rfl
  · intro time _
    change (nativeRun d x (time + 1)).1.state = _
    rw [sameAction, runStep]
    rfl
  · intro time _
    change (nativeRun d x (time + 1)).1.inputPos = _
    rw [sameAction, runStep]
    rfl
  · intro time _
    change (nativeRun d x (time + 1)).2 = _
    rw [sameAction, runStep]
    rfl
  · intro time _ k
    change (runTape d x k (time + 1)).head = _
    rw [tapeStep, head_apply, Transcript.tapeAction, sameAction]
    rfl

/-- Whole-run verification is equivalent to the exact simulation test,
with no promise on the machine's movements, writes, or output trace. -/
theorem endpoint_iff (d : Desc) (x : List ℕ) (T : ℕ) :
    (∃ tr : Transcript d, Checks d x T tr ∧
      ¬ (tr.mark T = .one ∧ (tr.state T).isNone = true)) ↔
    simulate d x T ≠ ([1], true) := by
  rw [ne_eq, simulate_match_iff]
  constructor
  · rintro ⟨tr, checks, observed⟩ accept
    obtain ⟨state, _, mark, _, _⟩ := checks_sound checks T le_rfl
    exact observed ⟨mark.trans accept.1, by rw [state]; exact accept.2⟩
  · intro reject
    exact ⟨honest d x, honest_checks d x T, reject⟩

end PvsNP.NativeVisitEffects


namespace PvsNP.NativeVisitEffects

open PvsNP.TapeSummary (OutputMark)

private def encodeMark : OutputMark → Option Bool
  | .empty => none
  | .one => some true
  | .other => some false

private def decodeMark : Option Bool → OutputMark
  | none => .empty
  | some true => .one
  | some false => .other

private theorem decode_encode (mark : OutputMark) : decodeMark (encodeMark mark) = mark := by
  cases mark <;> rfl

private theorem encode_decode (mark : Option Bool) : encodeMark (decodeMark mark) = mark := by
  cases mark with
  | none => rfl
  | some b => cases b <;> rfl

private theorem encode_emit (mark : OutputMark) (value : Option ℕ) :
    encodeMark (mark.emit value) =
      match value with
      | none => encodeMark mark
      | some a => if encodeMark mark = none ∧ a = 1 then some true else some false := by
  cases value with
  | none => rfl
  | some a =>
    cases mark <;> by_cases h : a = 1 <;> simp [encodeMark, OutputMark.emit, h]

theorem exposed_endpoint_iff (d : Desc) (x : List ℕ) (limit : ℕ) :
    let emit := fun (mark : Option Bool) (value : Option ℕ) =>
      match value with
      | none => mark
      | some a => if mark = none ∧ a = 1 then some true else some false
    (∃ (state : ℕ → Option ℕ) (input : ℕ → ℕ) (mark : ℕ → Option Bool)
      (head : Fin d.tapes → ℕ → ℤ) (effect : Fin d.tapes → ℕ → Option ℕ → Option ℕ),
      state 0 = some d.q₀ ∧ input 0 = 1 ∧ mark 0 = none ∧ (∀ k, head k 0 = 0) ∧
      (∀ time < limit,
        let read := fun k : Fin d.tapes => (List.range time).foldl (fun value step =>
          if head k time = head k step then effect k step value else value) none
        let stop : Act := ⟨.zero, [], none, none⟩
        let act : Act := match state time with
          | none => stop
          | some q =>
            match d.table.find? (fun row : Key × Act =>
                row.1 = ⟨q, inputSymbol x (input time), List.ofFn read⟩) with
            | none => stop
            | some row => row.2
        state (time + 1) = act.state ∧
        input (time + 1) = moveInput (input time) (inputSymbol x (input time)) act.inputTape ∧
        mark (time + 1) = emit (mark time) act.output ∧
        ∀ k : Fin d.tapes,
          let localAct := act.workTapes[k.val]?.getD (none, .zero)
          effect k time (read k) = localAct.1.getD (read k) ∧
          head k (time + 1) = head k time +
            (match localAct.2 with | .neg => -1 | .zero => 0 | .pos => 1)) ∧
      ¬ (mark limit = some true ∧ (state limit).isNone = true)) ↔
    simulate d x limit ≠ ([1], true) := by
  rw [← endpoint_iff]
  constructor
  · rintro ⟨state, input, mark, head, effect, startS, startI, startM, startH, valid, result⟩
    let tr : Transcript d := ⟨state, input, fun t => decodeMark (mark t), head, effect⟩
    refine ⟨tr, ⟨startS, startI, ?_, startH, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change decodeMark (mark 0) = _
      rw [startM]
      rfl
    · intro time before k
      exact ((valid time before).2.2.2 k).1
    · intro time before
      exact (valid time before).1
    · intro time before
      exact (valid time before).2.1
    · intro time before
      have update := (valid time before).2.2.1
      have emitted := encode_emit (decodeMark (mark time)) (tr.action x time).output
      rw [encode_decode] at emitted
      have encodedEq : encodeMark (decodeMark (mark (time + 1))) =
          encodeMark ((decodeMark (mark time)).emit (tr.action x time).output) := by
        rw [encode_decode, emitted]
        exact update
      simpa only [decode_encode] using congrArg decodeMark encodedEq
    · intro time before k
      exact ((valid time before).2.2.2 k).2
    · rintro ⟨isOne, halt⟩
      have encoded := congrArg encodeMark isOne
      change encodeMark (decodeMark (mark limit)) = some true at encoded
      rw [encode_decode] at encoded
      exact result ⟨encoded, halt⟩
  · rintro ⟨tr, valid, result⟩
    refine ⟨tr.state, tr.input, fun t => encodeMark (tr.mark t), tr.head, tr.effect,
      valid.startState, valid.startInput, ?_, valid.startHeads, ?_, ?_⟩
    · change encodeMark (tr.mark 0) = _
      rw [valid.startMark]
      rfl
    · intro time before
      refine ⟨valid.nextState time before, valid.nextInput time before, ?_, ?_⟩
      · change encodeMark (tr.mark (time + 1)) = _
        rw [valid.nextMark time before]
        exact encode_emit (tr.mark time) (tr.action x time).output
      · intro k
        exact ⟨valid.write time before k, valid.nextHeads time before k⟩
    · rintro ⟨isOne, halt⟩
      have decoded := congrArg decodeMark isOne
      change decodeMark (encodeMark (tr.mark limit)) = .one at decoded
      rw [decode_encode] at decoded
      exact result ⟨decoded, halt⟩

end PvsNP.NativeVisitEffects

theorem solution (d : Desc) (x : List ℕ) (limit : ℕ) :
    let emit := fun (mark : Option Bool) (value : Option ℕ) =>
      match value with
      | none => mark
      | some a => if mark = none ∧ a = 1 then some true else some false
    (∃ (state : ℕ → Option ℕ) (input : ℕ → ℕ) (mark : ℕ → Option Bool)
      (head : Fin d.tapes → ℕ → ℤ) (effect : Fin d.tapes → ℕ → Option ℕ → Option ℕ),
      state 0 = some d.q₀ ∧ input 0 = 1 ∧ mark 0 = none ∧ (∀ k, head k 0 = 0) ∧
      (∀ time < limit,
        let read := fun k : Fin d.tapes => (List.range time).foldl (fun value step =>
          if head k time = head k step then effect k step value else value) none
        let stop : Act := ⟨.zero, [], none, none⟩
        let act : Act := match state time with
          | none => stop
          | some q =>
            match d.table.find? (fun row : Key × Act =>
                row.1 = ⟨q, inputSymbol x (input time), List.ofFn read⟩) with
            | none => stop
            | some row => row.2
        state (time + 1) = act.state ∧
        input (time + 1) = moveInput (input time) (inputSymbol x (input time)) act.inputTape ∧
        mark (time + 1) = emit (mark time) act.output ∧
        ∀ k : Fin d.tapes,
          let localAct := act.workTapes[k.val]?.getD (none, .zero)
          effect k time (read k) = localAct.1.getD (read k) ∧
          head k (time + 1) = head k time +
            (match localAct.2 with | .neg => -1 | .zero => 0 | .pos => 1)) ∧
      ¬ (mark limit = some true ∧ (state limit).isNone = true)) ↔
    simulate d x limit ≠ ([1], true) := by
  exact PvsNP.NativeVisitEffects.exposed_endpoint_iff d x limit
