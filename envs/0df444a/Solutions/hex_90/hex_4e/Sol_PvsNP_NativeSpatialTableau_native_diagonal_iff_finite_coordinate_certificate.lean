-- Prove2me | solution 1 for PvsNP.NativeSpatialTableau.native_diagonal_iff_finite_coordinate_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T14:29:42.944713+00:00
-- url     : https://prove2.me/submissions/2f9e5cbc-b78e-4f09-8b33-d2ec689c831f

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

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

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.TapeSummary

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

end PvsNP.AddressTapeReplay

namespace PvsNP.NativeSpatialTableau

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.TapeSummary
open PvsNP.AddressTapeReplay (cell cell_apply read_eq_cell)

/-- Spatial coordinates stay fixed when a tape head moves. -/
structure Row (tapes : ℕ) where
  state : Option ℕ
  inputPos : ℕ
  mark : OutputMark
  cells : Fin tapes → ℤ → Option ℕ
  heads : Fin tapes → ℤ → Bool

attribute [ext] Row

def view (d : Desc) (c : SCfg × OutputMark) : Row d.tapes where
  state := c.1.state
  inputPos := c.1.inputPos
  mark := c.2
  cells i p := cell (tapeAt c.1.workTapes i.val) p
  heads i p := decide (p = (tapeAt c.1.workTapes i.val).head)

def workReads (d : Desc) (c : SCfg) (i : Fin d.tapes) : Option ℕ :=
  (tapeAt c.workTapes i.val).read

/-- The head flag is checked by looking one cell away at most. -/
def next (d : Desc) (x : List ℕ) (r : Row d.tapes) (a : Act) : Row d.tapes where
  state := a.state
  inputPos := moveInput r.inputPos (inputSymbol x r.inputPos) a.inputTape
  mark := r.mark.emit a.output
  cells i p :=
    if r.heads i p then (actAt a.workTapes i.val).1.getD (r.cells i p) else r.cells i p
  heads i p := r.heads i (p - ((actAt a.workTapes i.val).2 : ℤ))

def ReadOK {k : ℕ} (r : Row k) (read : Fin k → Option ℕ) : Prop :=
  ∀ i p, r.heads i p = true → read i = r.cells i p

theorem readOK_view (d : Desc) (c : SCfg × OutputMark) :
    ReadOK (view d c) (workReads d c.1) := by
  intro i p hp
  have eq : p = (tapeAt c.1.workTapes i.val).head := of_decide_eq_true hp
  subst p
  exact read_eq_cell _

theorem read_unique (d : Desc) (c : SCfg × OutputMark) {read : Fin d.tapes → Option ℕ}
    (h : ReadOK (view d c) read) : read = workReads d c.1 := by
  funext i
  simpa only [view, workReads, ← read_eq_cell] using
    h i (tapeAt c.1.workTapes i.val).head (by simp [view])

private theorem apply_head (t : Tape) (op : TapeAction) :
    (t.apply op).head = t.head + (op.2 : ℤ) := by
  obtain ⟨wr, m⟩ := op
  cases wr <;> cases m <;> simp [Tape.apply, Tape.move, Tape.write, SignType.cast] <;> omega

theorem view_apply (d : Desc) (x : List ℕ) (c : SCfg × OutputMark) (a : Act)
    (shape : c.1.workTapes.length = d.tapes) :
    view d (a.apply x c.1, c.2.emit a.output) = next d x (view d c) a := by
  apply Row.ext
  · rfl
  · rfl
  · rfl
  · funext i p
    simp only [view, next, Act.apply]
    rw [tapeAt_applyTapes _ _ _ (by rw [shape]; exact i.isLt), cell_apply]
    simp only [decide_eq_true_eq]
  · funext i p
    have hi : i.val < c.1.workTapes.length := by rw [shape]; exact i.isLt
    simp only [view, next, Act.apply, tapeAt_applyTapes _ _ _ hi, apply_head]
    have eq : p = (tapeAt c.1.workTapes i.val).head + ((actAt a.workTapes i.val).2 : ℤ) ↔
        p - ((actAt a.workTapes i.val).2 : ℤ) = (tapeAt c.1.workTapes i.val).head := by omega
    simp only [eq]

/-- This specification covers arbitrary native descriptions, including halted
states, missing keys and first-match lookup. -/
def chosen (d : Desc) (x : List ℕ) (r : Row d.tapes)
    (read : Fin d.tapes → Option ℕ) : Act :=
  selectAct d r.state (inputSymbol x r.inputPos) (List.ofFn read)

theorem advance_shape (d : Desc) (x : List ℕ) (c : SCfg × OutputMark)
    (shape : c.1.workTapes.length = d.tapes) :
    (advance d x c).1.workTapes.length = d.tapes := by
  rw [advance, step_eq_selectAct]
  simpa only [Act.apply, applyTapes_length] using shape

theorem view_advance (d : Desc) (x : List ℕ) (c : SCfg × OutputMark)
    (shape : c.1.workTapes.length = d.tapes) {read : Fin d.tapes → Option ℕ}
    (h : ReadOK (view d c) read) :
    view d (advance d x c) = next d x (view d c) (chosen d x (view d c) read) := by
  rw [read_unique d c h]
  unfold chosen
  have hr : List.ofFn (workReads d c.1) = c.1.workTapes.map Tape.read :=
    work_read_list _ shape
  rw [hr]
  rw [advance, step_eq_selectAct]
  exact view_apply d x c _ shape

def native (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × OutputMark :=
  (advance d x)^[t] (init d, .empty)

theorem native_succ (d : Desc) (x : List ℕ) (t : ℕ) :
    native d x (t+1) = advance d x (native d x t) :=
  Function.iterate_succ_apply' ..

theorem native_shape (d : Desc) (x : List ℕ) (t : ℕ) :
    (native d x t).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [native, init]
  | succ t ih => rw [native_succ]; exact advance_shape d x _ ih

def InCone (t : ℕ) (p : ℤ) : Prop := -(t : ℤ) ≤ p ∧ p ≤ t

instance (t : ℕ) (p : ℤ) : Decidable (InCone t p) := by
  unfold InCone
  infer_instance

private theorem inCone_succ {t : ℕ} {p : ℤ} (h : InCone t p) :
    InCone (t+1) p := by
  obtain ⟨l, r⟩ := h
  constructor <;> omega

private theorem inCone_shift {t : ℕ} {p : ℤ} (m : SignType) (h : InCone t (p - (m : ℤ))) :
    InCone (t+1) p := by
  obtain ⟨l, r⟩ := h
  cases m <;> simp [SignType.cast] at l r <;> constructor <;> omega

/-- Everything beyond distance t is forced to be blank after t steps. -/
def trim {k : ℕ} (t : ℕ) (r : Row k) : Row k :=
  { r with
    cells := fun i p => if InCone t p then r.cells i p else none
    heads := fun i p => if InCone t p then r.heads i p else false }

theorem trim_next (d : Desc) (x : List ℕ) (t : ℕ) (r : Row d.tapes) (a : Act) :
    trim (t+1) (next d x (trim t r) a) = next d x (trim t r) a := by
  apply Row.ext
  · rfl
  · rfl
  · rfl
  · funext i p
    by_cases h : InCone (t+1) p
    · simp [trim, h]
    · have h' : ¬ InCone t p := fun hp => h (inCone_succ hp)
      simp [trim, next, h, h']
  · funext i p
    by_cases h : InCone (t+1) p
    · simp [trim, h]
    · have h' : ¬ InCone t (p - ((actAt a.workTapes i.val).2 : ℤ)) :=
        fun hp => h (inCone_shift _ hp)
      simp [trim, next, h, h']

theorem native_trim (d : Desc) (x : List ℕ) (t : ℕ) :
    trim t (view d (native d x t)) = view d (native d x t) := by
  induction t with
  | zero =>
    apply Row.ext
    · rfl
    · rfl
    · rfl
    · funext i p
      have tape : tapeAt (init d).workTapes i.val = ⟨0, [], []⟩ := by
        simp [init, tapeAt, i.isLt]
      simp [native, trim, view, tape, cell]
    · funext i p
      have tape : tapeAt (init d).workTapes i.val = ⟨0, [], []⟩ := by
        simp [init, tapeAt, i.isLt]
      simp only [native, Function.iterate_zero, id_eq, trim, view, tape]
      by_cases h : InCone 0 p
      · simp [h]
      · have neq : p ≠ 0 := fun hp => h (by simp [hp, InCone])
        simp [h, neq]
  | succ t ih =>
    rw [native_succ, view_advance d x _ (native_shape d x t) (readOK_view d _)]
    let a := chosen d x (view d (native d x t)) (workReads d (native d x t).1)
    change trim (t+1) (next d x (view d (native d x t)) a) = _
    exact ih ▸ trim_next d x t (view d (native d x t)) a

/-- Pointwise equality with a blank-extended row is checked on the finite cone. -/
theorem trim_eq_iff {k t : ℕ} {r target : Row k} (trimmed : trim t target = target) :
    trim t r = target ↔ r.state = target.state ∧ r.inputPos = target.inputPos ∧
      r.mark = target.mark ∧
      (∀ i p, InCone t p → r.cells i p = target.cells i p) ∧
      (∀ i p, InCone t p → r.heads i p = target.heads i p) := by
  constructor
  · intro h
    have hs := congrArg Row.state h
    have hi := congrArg Row.inputPos h
    have hm := congrArg Row.mark h
    exact ⟨hs, hi, hm, by
      intro i p hp
      simpa [trim, hp] using congrArg (fun r => r.cells i p) h, by
      intro i p hp
      simpa [trim, hp] using congrArg (fun r => r.heads i p) h⟩
  · rintro ⟨hs, hi, hm, hc, hh⟩
    rw [← trimmed]
    apply Row.ext
    · exact hs
    · exact hi
    · exact hm
    · funext i p
      by_cases hp : InCone t p
      · simpa [trim, hp] using hc i p hp
      · simp [trim, hp]
    · funext i p
      by_cases hp : InCone t p
      · simpa [trim, hp] using hh i p hp
      · simp [trim, hp]

theorem readOK_trim_iff {k t : ℕ} {r : Row k} {read : Fin k → Option ℕ} :
    ReadOK (trim t r) read ↔
      ∀ i p, InCone t p → r.heads i p = true → read i = r.cells i p := by
  constructor
  · intro h i p hp head
    simpa [trim, hp] using h i p (by simpa [trim, hp] using head)
  · intro h i p head
    by_cases hp : InCone t p
    · simpa [trim, hp] using h i p hp (by simpa [trim, hp] using head)
    · simp [trim, hp] at head

/-- The candidate supplies point queries for rows and announces one read symbol
per tape at each time. Only the finite time cone is checked. -/
def FiniteChecks (d : Desc) (x : List ℕ) (T : ℕ)
    (rows : ℕ → Row d.tapes) (read : ℕ → Fin d.tapes → Option ℕ) : Prop :=
  trim 0 (rows 0) = view d (native d x 0) ∧
  ∀ t < T,
    let old := trim t (rows t)
    let expected := next d x old (chosen d x old (read t))
    ReadOK old (read t) ∧ trim (t+1) (rows (t+1)) = expected

/-- The finite constraints can be tested by separate queries at each coordinate. -/
def PointChecks (d : Desc) (x : List ℕ) (T : ℕ)
    (rows : ℕ → Row d.tapes) (read : ℕ → Fin d.tapes → Option ℕ) : Prop :=
  let initial := view d (native d x 0)
  (rows 0).state = initial.state ∧ (rows 0).inputPos = initial.inputPos ∧
  (rows 0).mark = initial.mark ∧
  (∀ i, (rows 0).cells i 0 = initial.cells i 0 ∧ (rows 0).heads i 0 = initial.heads i 0) ∧
  ∀ t < T,
    let old := trim t (rows t)
    let expected := next d x old (chosen d x old (read t))
    (∀ i p, InCone t p → (rows t).heads i p = true → read t i = (rows t).cells i p) ∧
    (rows (t+1)).state = expected.state ∧ (rows (t+1)).inputPos = expected.inputPos ∧
    (rows (t+1)).mark = expected.mark ∧
    (∀ i p, InCone (t+1) p → (rows (t+1)).cells i p = expected.cells i p) ∧
    (∀ i p, InCone (t+1) p → (rows (t+1)).heads i p = expected.heads i p)

theorem finiteChecks_iff_pointChecks (d : Desc) (x : List ℕ) (T : ℕ)
    (rows : ℕ → Row d.tapes) (read : ℕ → Fin d.tapes → Option ℕ) :
    FiniteChecks d x T rows read ↔ PointChecks d x T rows read := by
  unfold FiniteChecks PointChecks
  dsimp only
  have cone0 (p : ℤ) : InCone 0 p ↔ p = 0 := by unfold InCone; omega
  rw [trim_eq_iff (native_trim d x 0)]
  simp only [cone0, forall_eq]
  constructor
  · rintro ⟨⟨hs, hi, hm, hc, hh⟩, step⟩
    refine ⟨hs, hi, hm, fun i => ⟨hc i, hh i⟩, fun t ht => ?_⟩
    obtain ⟨hr, he⟩ := step t ht
    exact ⟨readOK_trim_iff.mp hr, (trim_eq_iff (trim_next d x t (rows t) _)).mp he⟩
  · rintro ⟨hs, hi, hm, h, step⟩
    refine ⟨⟨hs, hi, hm, fun i => (h i).1, fun i => (h i).2⟩, fun t ht => ?_⟩
    obtain ⟨hr, he⟩ := step t ht
    exact ⟨readOK_trim_iff.mpr hr, (trim_eq_iff (trim_next d x t (rows t) _)).mpr he⟩

/-- Every locally accepted finite tableau agrees with the actual native run. -/
theorem finite_exact (d : Desc) (x : List ℕ) {T : ℕ}
    {rows : ℕ → Row d.tapes} {read : ℕ → Fin d.tapes → Option ℕ}
    (h : FiniteChecks d x T rows read) (t : ℕ) (ht : t ≤ T) :
    trim t (rows t) = view d (native d x t) := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    obtain ⟨hr, hs⟩ := h.2 t (by omega)
    rw [ih (by omega)] at hr hs
    rw [hs, native_succ, view_advance d x _ (native_shape d x t) hr]

theorem finite_checks_complete (d : Desc) (x : List ℕ) (T : ℕ) :
    FiniteChecks d x T (fun t => view d (native d x t))
      (fun t => workReads d (native d x t).1) := by
  refine ⟨native_trim d x 0, fun t _ => ?_⟩
  dsimp only
  rw [native_trim, native_trim, native_succ,
    view_advance d x _ (native_shape d x t) (readOK_view d _)]
  exact ⟨readOK_view d _, rfl⟩

/-- A checked tableau with a nonmatching terminal mark exists exactly when the
native bounded diagonal takes its nonmatching branch. -/
theorem finite_nonmatch_iff (d : Desc) (x : List ℕ) (T : ℕ) :
    simulate d x T ≠ ([1], true) ↔
      ∃ rows read, FiniteChecks d x T rows read ∧
        ¬ ((rows T).mark = .one ∧ (rows T).state.isNone = true) := by
  rw [ne_eq, simulate_match_iff]
  change (¬ ((native d x T).2 = .one ∧ (native d x T).1.state.isNone = true)) ↔ _
  constructor
  · intro h
    exact ⟨_, _, finite_checks_complete d x T, h⟩
  · rintro ⟨rows, read, checks, h⟩ real
    have exactRow := finite_exact d x checks T le_rfl
    have hm := congrArg Row.mark exactRow
    have hs := congrArg Row.state exactRow
    change (rows T).mark = (native d x T).2 at hm
    change (rows T).state = (native d x T).1.state at hs
    exact h ⟨hm.trans real.1, hs ▸ real.2⟩

theorem point_nonmatch_iff (d : Desc) (x : List ℕ) (T : ℕ) :
    simulate d x T ≠ ([1], true) ↔
      ∃ rows read, PointChecks d x T rows read ∧
        ¬ ((rows T).mark = .one ∧ (rows T).state.isNone = true) := by
  simp only [← finiteChecks_iff_pointChecks, finite_nonmatch_iff]


def code : OutputMark → Option Bool
  | .empty => none
  | .one => some true
  | .other => some false

def fromCode : Option Bool → OutputMark
  | none => .empty
  | some true => .one
  | some false => .other

theorem code_fromCode (m : Option Bool) : code (fromCode m) = m := by
  rcases m with _ | (_|_) <;> rfl

theorem fromCode_code (m : OutputMark) : fromCode (code m) = m := by
  cases m <;> rfl

theorem code_injective : Function.Injective code := by
  intro a b h
  exact (fromCode_code a).symm.trans ((congrArg fromCode h).trans (fromCode_code b))

theorem code_one {m : OutputMark} : code m = some true ↔ m = .one := by
  cases m <;> decide

theorem code_emit (m : OutputMark) (s : Option ℕ) :
    code (m.emit s) = match s with
      | none => code m
      | some a => some (decide (code m = none ∧ a = 1)) := by
  cases s with
  | none => rfl
  | some a => cases m <;> by_cases h : a = 1 <;> simp [h, OutputMark.emit, code]

theorem selectAct_form (d : Desc) (state input : Option ℕ) (read : List (Option ℕ)) :
    selectAct d state input read =
      match state with
      | none => ⟨.zero, [], none, none⟩
      | some q => ((d.table.find? (·.1 = ⟨q, input, read⟩)).map Prod.snd).getD
        ⟨.zero, [], none, none⟩ := by
  cases state with
  | none => rfl
  | some q =>
    cases h : d.table.find? (·.1 = ⟨q, input, read⟩) with
    | none => simp only [selectAct, h]; rfl
    | some row => simp [selectAct, h]

theorem start_cells (d : Desc) (x : List ℕ) (i : Fin d.tapes) :
    (view d (native d x 0)).cells i 0 = none := by
  have tape : tapeAt (init d).workTapes i.val = ⟨0, [], []⟩ := by
    simp [init, tapeAt, i.isLt]
  simp [view, native, tape, cell]

theorem start_heads (d : Desc) (x : List ℕ) (i : Fin d.tapes) :
    (view d (native d x 0)).heads i 0 = true := by
  have tape : tapeAt (init d).workTapes i.val = ⟨0, [], []⟩ := by
    simp [init, tapeAt, i.isLt]
  simp [view, native, tape]


end PvsNP.NativeSpatialTableau

open PvsNP.NativeSpatialTableau PvsNP.TapeSummary PvsNP.DescStackMicrosteps

theorem solution
    (d : Desc) (x : List ℕ) (T : ℕ) :
    let inside := fun (t : ℕ) (p : ℤ) => -(t : ℤ) ≤ p ∧ p ≤ t
    let stop : Act := ⟨.zero, [], none, none⟩
    let action := fun (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) =>
      match state with
      | none => stop
      | some q => ((d.table.find? (fun (row : Key × Act) => row.1 = (⟨q, input, reads⟩ : Key))).map Prod.snd).getD stop
    let emit := fun (mark : Option Bool) (symbol : Option ℕ) =>
      match symbol with
      | none => mark
      | some s => some (decide (mark = none ∧ s = 1))
    simulate d x T ≠ ([1], true) ↔
      ∃ (state : ℕ → Option ℕ) (inputPos : ℕ → ℕ) (mark : ℕ → Option Bool)
        (cells : ℕ → Fin d.tapes → ℤ → Option ℕ) (heads : ℕ → Fin d.tapes → ℤ → Bool)
        (read : ℕ → Fin d.tapes → Option ℕ),
        state 0 = some d.q₀ ∧ inputPos 0 = 1 ∧ mark 0 = none ∧
        (∀ i, cells 0 i 0 = none ∧ heads 0 i 0 = true) ∧
        (∀ t < T,
          let sym := inputSymbol x (inputPos t)
          let a := action (state t) sym (List.ofFn (read t))
          let tapeAction (i : Fin d.tapes) : Option (Option ℕ) × SignType :=
            a.workTapes[i.val]?.getD (none, .zero)
          let oldCell := fun i p => if inside t p then cells t i p else none
          let oldHead := fun i p => if inside t p then heads t i p else false
          (∀ i p, inside t p → heads t i p = true → read t i = cells t i p) ∧
          state (t+1) = a.state ∧
          inputPos (t+1) = moveInput (inputPos t) sym a.inputTape ∧
          mark (t+1) = emit (mark t) a.output ∧
          (∀ i p, inside (t+1) p →
            cells (t+1) i p =
              if oldHead i p then (tapeAction i).1.getD (oldCell i p) else oldCell i p) ∧
          (∀ i p, inside (t+1) p →
            heads (t+1) i p = oldHead i (p - ((tapeAction i).2 : ℤ)))) ∧
        ¬ (mark T = some true ∧ (state T).isNone = true) := by
  dsimp only
  rw [point_nonmatch_iff]
  constructor
  · rintro ⟨rows, read, h, terminal⟩
    refine ⟨fun t => (rows t).state, fun t => (rows t).inputPos,
      fun t => code (rows t).mark, fun t => (rows t).cells, fun t => (rows t).heads, read, ?_⟩
    obtain ⟨s, ip, mk, initCells, steps⟩ := h
    refine ⟨s, ip, congrArg code mk, ?_, ?_, ?_⟩
    · intro i
      simpa only [start_cells, start_heads] using initCells i
    · intro t ht
      obtain ⟨r, s, ip, mk, cl, hd⟩ := steps t ht
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [next, chosen, trim, selectAct_form] using s
      · simpa only [next, chosen, trim, selectAct_form] using ip
      · simpa only [next, chosen, trim, selectAct_form, code_emit] using congrArg code mk
      · simpa only [next, chosen, trim, selectAct_form, actAt, InCone] using cl
      · simpa only [next, chosen, trim, selectAct_form, actAt, InCone] using hd
    · rintro ⟨mk, s⟩
      exact terminal ⟨code_one.mp mk, s⟩
  · rintro ⟨state, ip, mark, cells, heads, read, s, p, mk, initial, steps, terminal⟩
    let rows : ℕ → Row d.tapes :=
      fun t => ⟨state t, ip t, fromCode (mark t), cells t, heads t⟩
    refine ⟨rows, read, ⟨s, p, congrArg fromCode mk, ?_, ?_⟩, ?_⟩
    · intro i
      simpa only [start_cells, start_heads] using initial i
    · intro t ht
      obtain ⟨r, s, ip, mk, cl, hd⟩ := steps t ht
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [rows, next, chosen, trim, selectAct_form] using s
      · simpa only [rows, next, chosen, trim, selectAct_form] using ip
      · symm
        apply code_injective
        simpa only [rows, next, chosen, trim, selectAct_form, code_emit, code_fromCode]
          using mk.symm
      · simpa only [rows, next, chosen, trim, selectAct_form, actAt, InCone] using cl
      · simpa only [rows, next, chosen, trim, selectAct_form, actAt, InCone] using hd
    · rintro ⟨mk, s⟩
      have hm := congrArg code mk
      change code (fromCode (mark T)) = code .one at hm
      rw [code_fromCode] at hm
      exact terminal ⟨hm, s⟩

#print axioms solution
