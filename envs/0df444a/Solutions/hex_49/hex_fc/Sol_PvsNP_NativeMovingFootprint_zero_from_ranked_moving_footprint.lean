-- Prove2me | solution 1 for PvsNP.NativeMovingFootprint.zero_from_ranked_moving_footprint
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T05:40:04.704958+00:00
-- url     : https://prove2.me/submissions/554efdec-050b-4200-9f95-f4e5b5ae7277

import Definitions.hex_82.hex_27.Def_PvsNP_NativeMovingFootprint

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeMovingFootprint

namespace PvsNP.DescStackMicrosteps
open Turing.MultiTapeTM.Universal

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

namespace PvsNP.WorkTapeAlphabet
open Turing.MultiTapeTM.Universal

@[simp] theorem writesWithin_nil (As : Alphabets) : writesWithin As [] = true := by
  cases As <;> rfl

private theorem list_head_ok {A : Alphabet} {xs : List Symbol}
    (blank : none ∈ A) (contents : ∀ a ∈ xs, a ∈ A) : xs.headD none ∈ A := by
  cases xs with
  | nil => exact blank
  | cons first rest => exact contents first (by simp)

private theorem tape_move_ok (A : Alphabet) (t : Tape) (compatible : TapeOK A t)
    (m : SignType) : TapeOK A (t.move m) := by
  obtain ⟨blank,left,right⟩ := compatible
  cases m with
  | zero => exact ⟨blank,left,right⟩
  | pos =>
    refine ⟨blank,?_,fun a ha => right a (List.mem_of_mem_tail ha)⟩
    intro a present
    rcases List.mem_cons.mp present with rfl | h
    · exact list_head_ok blank right
    · exact left a h
  | neg =>
    refine ⟨blank,fun a ha => left a (List.mem_of_mem_tail ha),?_⟩
    intro a present
    rcases List.mem_cons.mp present with rfl | h
    · exact list_head_ok blank left
    · exact right a h

private theorem tape_write_ok (A : Alphabet) (t : Tape) (compatible : TapeOK A t)
    (symbol : Symbol) (allow : symbol ∈ A) : TapeOK A (t.write symbol) := by
  refine ⟨compatible.1,compatible.2.1,?_⟩
  intro a present
  rcases List.mem_cons.mp present with rfl | inner
  · exact allow
  · exact compatible.2.2 a (List.mem_of_mem_tail inner)

private theorem tape_apply_ok (A : Alphabet) (t : Tape) (good : TapeOK A t)
    (op : TapeOp) (fit : op.1.elim true (fun symbol => decide (symbol ∈ A)) = true) :
    TapeOK A (t.apply op) := by
  rcases op with ⟨write,move⟩
  apply tape_move_ok
  cases write with
  | none => exact good
  | some v => exact tape_write_ok A t good v (of_decide_eq_true fit)

/-- Every sequence of permitted writes and moves preserves the support
invariant of both halves of every tape. -/
theorem applyTapes_ok (As : Alphabets) (ts : List Tape) (ops : List TapeOp)
    (good : TapesOK As ts) (fit : writesWithin As ops = true) :
    TapesOK As (applyTapes ts ops) := by
  induction As generalizing ts ops with
  | nil =>
    cases ts with
    | nil => trivial
    | cons t ts => exact False.elim good
  | cons A As ih =>
    cases ts with
    | nil => exact False.elim good
    | cons t ts =>
      cases ops with
      | nil => exact good
      | cons op rest =>
        rcases op with ⟨write,move⟩
        have both : write.elim true (fun a => decide (a ∈ A)) = true ∧
            writesWithin As rest = true := Bool.and_eq_true_iff.mp fit
        exact ⟨tape_apply_ok A t good.1 (write,move) both.1,ih _ _ good.2 both.2⟩

theorem reads_admitted (As : Alphabets) (ts : List Tape) (good : TapesOK As ts) :
    admitted As (ts.map Tape.read) = true := by
  induction As generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t ts => exact False.elim good
  | cons A As ih =>
    cases ts with
    | nil => exact False.elim good
    | cons t ts =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (list_head_ok good.1.1 good.1.2.2),ih ts good.2⟩

theorem init_ok (d : Desc) (As : Alphabets) (width : As.length = d.tapes)
    (blank : ∀ A ∈ As, none ∈ A) : TapesOK As (init d).workTapes := by
  change TapesOK As (List.replicate d.tapes ⟨0,[],[]⟩)
  rw [← width]
  clear width d
  induction As with
  | nil => trivial
  | cons A As ih =>
    exact ⟨⟨blank A (by simp),by simp,by simp⟩, ih (fun B hb => blank B (by simp [hb]))⟩
end PvsNP.WorkTapeAlphabet

namespace PvsNP.AddressTapeReplay
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps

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

namespace PvsNP.AddressTraceCriterion
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps

theorem head_apply (tape : Tape) (action : TapeAction) :
    (tape.apply action).head = tape.head + displacement action.2 := by
  rcases action with ⟨wr,m⟩
  cases wr <;> cases m <;>
    simp [Tape.apply,Tape.move,Tape.write,displacement,sub_eq_add_neg]
end PvsNP.AddressTraceCriterion

namespace PvsNP.RankedReachability
theorem reaches_by_initial_rank {S : Type*} (states : ℕ → S) (event : ℕ → Prop)
    (invariant : S → Prop) (rank : S → ℕ) (T : ℕ)
    (initial : invariant (states 0)) (budget : rank (states 0) ≤ T)
    (positive : ∀ s, invariant s → 0 < rank s)
    (progress : ∀ t < T, invariant (states t) →
      event t ∨ (invariant (states (t + 1)) ∧ rank (states (t + 1)) < rank (states t))) :
    ∃ t < T, event t := by
  by_contra never
  have all (t : ℕ) (within : t ≤ T) :
      invariant (states t) ∧ rank (states t) + t ≤ rank (states 0) := by
    induction t with
    | zero => exact ⟨initial, by simp⟩
    | succ t previous =>
      obtain ⟨visible, small⟩ := previous (by omega)
      rcases progress t (by omega) visible with seen | ⟨next, decreases⟩
      · exact (never ⟨t, by omega, seen⟩).elim
      · exact ⟨next, by omega⟩
  obtain ⟨last, small⟩ := all T le_rfl
  have nonzero := positive _ last
  omega
end PvsNP.RankedReachability

namespace PvsNP.NativeRankedWatchTape
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps PvsNP.WorkTapeAlphabet

private theorem selected_writesWithin (d : Desc) (As : Alphabets)
    (valid : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) :
    writesWithin As (selectAct d state input reads).workTapes = true := by
  cases state with
  | none =>
    change writesWithin As [] = true
    simp
  | some q =>
    simp only [selectAct]
    cases selection : d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none =>
      change writesWithin As [] = true
      simp
    | some row => exact valid row (List.mem_of_find?_eq_some selection)

def run (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × List ℕ :=
  (stepOut d x)^[t] (init d, [])

theorem run_succ (d : Desc) (x : List ℕ) (t : ℕ) :
    run d x (t+1) = stepOut d x (run d x t) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

theorem run_tapes (d : Desc) (x : List ℕ) (t : ℕ) :
    (run d x t).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [run, init]
  | succ t previous =>
    rw [run_succ, stepOut, step_eq_selectAct]
    exact (applyTapes_length _ _).trans previous

theorem run_tapesOK (d : Desc) (x : List ℕ) (As : Alphabets)
    (width : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true) (t : ℕ) :
    TapesOK As (run d x t).1.workTapes := by
  induction t with
  | zero => exact init_ok d As width blanks
  | succ t old =>
    rw [run_succ, stepOut, step_eq_selectAct]
    exact applyTapes_ok _ _ _ old (selected_writesWithin d As allowed _ _ _)

theorem mem_run_output_at (d : Desc) (x : List ℕ) (T v : ℕ) :
    v ∈ (run d x T).2 ↔ ∃ t < T, (step d x (run d x t).1).2 = some v := by
  induction T with
  | zero => simp [run]
  | succ T previous =>
    rw [run_succ, stepOut, List.mem_append, previous]
    have last : v ∈ (step d x (run d x T).1).2.toList ↔
        (step d x (run d x T).1).2 = some v := by
      cases output : (step d x (run d x T).1).2 <;> simp [eq_comm]
    rw [last]
    constructor
    · rintro (⟨t, inside, emits⟩ | lastTick)
      · exact ⟨t, by omega, emits⟩
      · exact ⟨T, by omega, lastTick⟩
    · rintro ⟨t, before, tick⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | same
      · exact Or.inl ⟨t, earlier, tick⟩
      · exact Or.inr (same ▸ tick)
end PvsNP.NativeRankedWatchTape

namespace PvsNP.NativeMovingFootprint
open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.WorkTapeAlphabet PvsNP.AddressTapeReplay
open PvsNP.RankedReachability
open PvsNP.NativeRankedWatchTape (run run_succ run_tapes run_tapesOK mem_run_output_at)
open PvsNP.AddressTraceCriterion (displacement head_apply)

theorem reads_consistent (d : Desc) (s : SCfg) (places : Footprint d)
    (width : s.workTapes.length = d.tapes) :
    consistent (project d s places) (s.workTapes.map Tape.read) := by
  intro k _
  have atK : k.val < s.workTapes.length := width.symm ▸ k.isLt
  have tapeAtK : tapeAt s.workTapes k.val = s.workTapes[k.val] := by
    simp [tapeAt, List.getElem?_eq_getElem atK]
  simp only [project, List.getElem?_map]
  rw [List.getElem?_eq_getElem atK, Option.map_some, tapeAtK, read_eq_cell]

theorem update_project_exact (d : Desc) (x : List ℕ) (s : SCfg)
    (width : s.workTapes.length = d.tapes)
    (oldPlaces newPlaces : Footprint d) :
    let next := step d x s
    let realReads := s.workTapes.map Tape.read
    let old := project d s oldPlaces
    let actual := project d next.1 newPlaces
    (update x old (select x old realReads) newPlaces actual.contents,
      (select x old realReads).output) = (actual, next.2) := by
  dsimp only
  rw [step_eq_selectAct]
  let a := selectAct d s.state (inputSymbol x s.inputPos) (s.workTapes.map Tape.read)
  change (update x (project d s oldPlaces) a newPlaces (project d (a.apply x s) newPlaces).contents,
    a.output) = (project d (a.apply x s) newPlaces, a.output)
  congr 1
  have tapes (k : Fin d.tapes) :
      tapeAt (a.apply x s).workTapes k.val =
        (tapeAt s.workTapes k.val).apply (actAt a.workTapes k.val) :=
    tapeAt_applyTapes _ _ _ (width.symm ▸ k.isLt)
  have heads :
      (fun k : Fin d.tapes => (tapeAt s.workTapes k.val).head +
        displacement (actAt a.workTapes k.val).2) =
      (fun k : Fin d.tapes => (tapeAt (a.apply x s).workTapes k.val).head) := by
    funext k
    rw [tapes, head_apply]
  have contents : (update x (project d s oldPlaces) a newPlaces
        (project d (a.apply x s) newPlaces).contents).contents =
      (project d (a.apply x s) newPlaces).contents := by
    funext k p
    change (if p.val = (tapeAt s.workTapes k.val).head then
        (actAt a.workTapes k.val).1.getD (if p.val ∈ oldPlaces k then
          cell (tapeAt s.workTapes k.val) p.val
        else cell (tapeAt (a.apply x s).workTapes k.val) p.val)
      else if p.val ∈ oldPlaces k then cell (tapeAt s.workTapes k.val) p.val
      else cell (tapeAt (a.apply x s).workTapes k.val) p.val) =
        cell (tapeAt (a.apply x s).workTapes k.val) p.val
    rw [tapes]
    by_cases known : p.val ∈ oldPlaces k
    · simp [known, cell_apply]
    · simp only [known, if_false]
      rw [cell_apply]
      split
      · cases (actAt a.workTapes k.val).1 <;> rfl
      · rfl
  cases eq : (update x (project d s oldPlaces) a newPlaces
          (project d (a.apply x s) newPlaces).contents) with
  | mk state input head places observed =>
    dsimp [update, project] at eq
    cases eq
    dsimp [project, update, Act.apply] at contents ⊢
    rw [heads]
    congr

private theorem tapeAt_ok (As : Alphabets) (ts : List Tape) (consistent : TapesOK As ts)
    (i : ℕ) (inside : i < As.length) :
    TapeOK (As[i]?.getD ∅) (tapeAt ts i) := by
  induction i generalizing As ts with
  | zero =>
    cases As with
    | nil => simp at inside
    | cons A As =>
      cases ts with
      | nil => exact False.elim consistent
      | cons t ts => exact consistent.1
  | succ i previous =>
    cases As with
    | nil => simp at inside
    | cons A As =>
      cases ts with
      | nil => exact False.elim consistent
      | cons t ts => exact previous As ts consistent.2 (Nat.lt_of_succ_lt_succ inside)

private theorem cell_ok (A : Alphabet) (t : Tape) (good : TapeOK A t) (p : ℤ) :
    cell t p ∈ A := by
  have lookup (side : List (Option ℕ)) (admitted : ∀ v ∈ side, v ∈ A) (i : ℕ) :
      side[i]?.getD none ∈ A := by
    cases found : side[i]? with
    | none => exact good.1
    | some value => exact admitted value (List.mem_of_getElem? found)
  unfold cell
  split
  · exact lookup t.right good.2.2 _
  · exact lookup t.left good.2.1 _

private def sampled (d : Desc) (x : List ℕ)
    (initialPlaces : Footprint d) (choosePlaces : Policy d) : ℕ → Snapshot d
  | 0 => project d (init d) initialPlaces
  | t+1 =>
    let s := sampled d x initialPlaces choosePlaces t
    let reads := (run d x t).1.workTapes.map Tape.read
    project d (run d x (t+1)).1 (choosePlaces s reads)

private theorem sampled_project (d : Desc) (x : List ℕ) (start : Footprint d)
    (policy : Policy d) (t : ℕ) :
    sampled d x start policy t =
      project d (run d x t).1 (sampled d x start policy t).places := by
  cases t <;> rfl

/-- The finite observation set may change on each step. Old stored
symbols survive unless overwritten. Any newly exposed old content is
checked universally over the permitted alphabet. -/
theorem zero_of_ranked_moving_footprint (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (width : As.length = d.tapes)
    (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (start : Footprint d) (policy : Policy d)
    (invariant : Snapshot d → Prop) (rank : Snapshot d → ℕ)
    (initial : invariant (project d (init d) start))
    (budget : rank (project d (init d) start) ≤ T)
    (positive : ∀ s, invariant s → 0 < rank s)
    (progress : ∀ s reads, invariant s → admitted As reads = true → consistent s reads →
      ∀ fresh : Contents (policy s reads), revealedAdmitted As (policy s reads) fresh →
      let act := select x s reads
      let next := update x s act (policy s reads) fresh
      act.output = some 0 ∨ (invariant next ∧ rank next < rank s)) :
    0 ∈ (simulate d x T).1 := by
  let views := sampled d x start policy
  let event := fun t => (step d x (run d x t).1).2 = some 0
  have found := reaches_by_initial_rank views event invariant rank T initial budget positive ?_
  · exact (mem_run_output_at d x T 0).mpr found
  · intro t _ inInv
    let c := (run d x t).1
    let reads := c.workTapes.map Tape.read
    let past := (views t).places
    let next := policy (views t) reads
    let fresh : Contents next := (project d (step d x c).1 next).contents
    have oldAsProjection : views t = project d c past := sampled_project _ _ _ _ _
    have activeWidth := run_tapes d x t
    have good := run_tapesOK d x As width blanks allowed t
    have readsOK : admitted As reads = true := reads_admitted As _ good
    have agree : consistent (views t) reads := by
      rw [oldAsProjection]
      exact reads_consistent d c past activeWidth
    have actualNext : (run d x (t+1)).1 = (step d x c).1 := by
      rw [run_succ]
      rfl
    have nextOK : TapesOK As (step d x c).1.workTapes := by
      rw [← actualNext]
      exact run_tapesOK d x As width blanks allowed (t+1)
    have freshOK : revealedAdmitted As next fresh := by
      intro k p
      change cell (tapeAt (step d x c).1.workTapes k.val) p.val ∈ As[k.val]?.getD ∅
      exact cell_ok _ _ (tapeAt_ok As _ nextOK k.val (width.symm ▸ k.isLt)) _
    have exactUpdate :
        (update x (views t) (select x (views t) reads) next fresh,
          (select x (views t) reads).output) =
          (views (t+1), (step d x c).2) := by
      have nextView : views (t+1) = project d (step d x c).1 next := by
        change project d (run d x (t+1)).1 next = _
        rw [actualNext]
      -- Freeze the footprint and fresh values when substituting the current view.
      have exactStep := update_project_exact d x c activeWidth past next
      dsimp only at exactStep
      have usingCurrent : ∀ old : Snapshot d, old = project d c past →
          (update x old (select x old reads) next fresh, (select x old reads).output) =
            (project d (step d x c).1 next, (step d x c).2) := by
        intro old h
        rw [h]
        exact exactStep
      rw [nextView]
      exact usingCurrent (views t) oldAsProjection
    have guarantee := progress (views t) reads inInv readsOK agree fresh freshOK
    dsimp only at guarantee
    have updated : update x (views t) (select x (views t) reads) next fresh =
        views (t+1) := congrArg Prod.fst exactUpdate
    have output : (select x (views t) reads).output = (step d x c).2 :=
      congrArg Prod.snd exactUpdate
    change (select x (views t) reads).output = some 0 ∨
      (invariant (update x (views t) (select x (views t) reads) next fresh) ∧
       rank (update x (views t) (select x (views t) reads) next fresh) < rank (views t)) at guarantee
    rw [updated, output] at guarantee
    exact guarantee
end PvsNP.NativeMovingFootprint

theorem solution (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (width : As.length = d.tapes)
    (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (start : Footprint d) (policy : Policy d)
    (invariant : Snapshot d → Prop) (rank : Snapshot d → ℕ)
    (initial : invariant (project d (init d) start))
    (budget : rank (project d (init d) start) ≤ T)
    (positive : ∀ s, invariant s → 0 < rank s)
    (progress : ∀ s reads, invariant s → admitted As reads = true → consistent s reads →
      ∀ fresh : Contents (policy s reads), revealedAdmitted As (policy s reads) fresh →
      let act := select x s reads
      let next := update x s act (policy s reads) fresh
      act.output = some 0 ∨ (invariant next ∧ rank next < rank s)) :
    0 ∈ (simulate d x T).1 := by
  exact PvsNP.NativeMovingFootprint.zero_of_ranked_moving_footprint d x T As width blanks
    allowed start policy invariant rank initial budget positive progress

#print axioms solution
