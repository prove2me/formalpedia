-- Prove2me | solution 1 for PvsNP.native_work_cell_eq_sum_of_visit_deltas
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:22:38.972109+00:00
-- url     : https://prove2.me/submissions/c846ab55-6ba5-4a23-bbc9-0fa2f0b979b2

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

namespace PvsNP.AddressTapeReplay

abbrev TapeAction := Option (Option ℕ) × SignType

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

namespace PvsNP.NativeVisitEffects

open PvsNP.AddressTapeReplay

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

end PvsNP.NativeVisitEffects

theorem solution {R : Type} [AddCommGroup R] (tag : Option ℕ → R)
    (tape : ℕ → Tape) (action : ℕ → Option (Option ℕ) × SignType) (delta : ℕ → R)
    (advanceTape : ∀ t, tape (t + 1) = (tape t).apply (action t))
    (agree : ∀ t, tag ((action t).1.getD (tape t).read) = tag (tape t).read + delta t)
    (address : ℤ) (time : ℕ) :
    let cell := fun (t : Tape) (p : ℤ) =>
      if t.head ≤ p then t.right[(p - t.head).toNat]?.getD none
      else t.left[(t.head - p - 1).toNat]?.getD none
    tag (cell (tape time) address) = tag (cell (tape 0) address) +
      ∑ s ∈ Finset.range time, if address = (tape s).head then delta s else 0 := by
  exact PvsNP.NativeVisitEffects.tagged_cell_eq_sum_of_deltas tag tape action delta advanceTape agree address time
