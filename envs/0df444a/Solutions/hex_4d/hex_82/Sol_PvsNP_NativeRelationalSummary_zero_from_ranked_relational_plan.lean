-- Prove2me | solution 1 for PvsNP.NativeRelationalSummary.zero_from_ranked_relational_plan
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T06:13:51.116203+00:00
-- url     : https://prove2.me/submissions/e5d555a3-70a1-477b-a2f7-e0a57f27772f

import Definitions.hex_00.hex_b6.Def_PvsNP_NativeRelationalSummary

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeRelationalSummary
open PvsNP.NativeCellSummary (project)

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

namespace PvsNP.NativeCellSummary

open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps
open PvsNP.AddressTraceCriterion (head_apply)

theorem advance_exact (d : Desc) (x : List ℕ) (c : SCfg)
    (width : c.workTapes.length = d.tapes) :
    let a := selectAct d c.state (inputSymbol x c.inputPos) (c.workTapes.map Tape.read)
    advanceControl x (project d c) a = project d (step d x c).1 := by
  dsimp only
  rw [step_eq_selectAct]
  unfold advanceControl project
  simp only [Act.apply]
  congr 1
  funext k
  rw [tapeAt_applyTapes _ _ _ (width.symm ▸ k.isLt), head_apply]

end PvsNP.NativeCellSummary
namespace PvsNP.NativeRelationalSummary

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.AddressTapeReplay PvsNP.WorkTapeAlphabet
open PvsNP.NativeCellSummary (Control project advanceControl advance_exact)
open PvsNP.NativeRankedWatchTape (run run_succ run_tapes run_tapesOK mem_run_output_at)
open PvsNP.RankedReachability (reaches_by_initial_rank)
open PvsNP.RelationalTapePatches (Store Patch applyPatch)

theorem profile_exact (d : Desc) (c : SCfg) (width : c.workTapes.length = d.tapes) :
    readProfile (project d c) (memoryOf d c) = c.workTapes.map Tape.read := by
  rw [← work_read_list c.workTapes width]
  unfold readProfile
  congr 1
  funext k
  exact (read_eq_cell _).symm

theorem patch_exact (d : Desc) (x : List ℕ) (c : SCfg) (width : c.workTapes.length = d.tapes) :
    let a := selectAct d c.state (inputSymbol x c.inputPos) (c.workTapes.map Tape.read)
    applyPatch (writePatch (project d c) a) (memoryOf d c) = memoryOf d (step d x c).1 := by
  dsimp only
  funext address
  obtain ⟨k, p⟩ := address
  have inside : k.val < c.workTapes.length := width.symm ▸ k.isLt
  rw [step_eq_selectAct]
  simp only [memoryOf, Act.apply]
  rw [tapeAt_applyTapes _ _ _ inside, cell_apply]
  unfold applyPatch writePatch
  change (if p = (tapeAt c.workTapes k.val).head then _ else none).getD _ = _
  split <;> rfl

private def summaries {d : Desc} {arity : ℕ} {State Query : Type*}
    (plan : Plan d arity State Query) (trajectory : ℕ → SCfg) : ℕ → State
  | 0 => plan.start
  | t+1 => plan.advance (project d (trajectory t)) (summaries plan trajectory t)
      ((trajectory t).workTapes.map Tape.read)

/-- Each checked successor relation uses only its cited old relations and the
actual head reads and writes. Cited relations need not decide any cell alone. -/
theorem zero_event_of_relational_plan (d : Desc) (x : List ℕ) (T : ℕ) (As : Alphabets)
    {arity : ℕ} {State Query : Type*} (plan : Plan d arity State Query) (valid : Valid x As plan)
    (trajectory : ℕ → SCfg) (stepEq : ∀ t, trajectory (t+1) = (step d x (trajectory t)).1)
    (width : ∀ t, (trajectory t).workTapes.length = d.tapes)
    (admissible : ∀ t, admitted As ((trajectory t).workTapes.map Tape.read) = true)
    (initial : plan.invariant (project d (trajectory 0)) plan.start)
    (startRelations : ∀ q, (plan.clause plan.start q).holds (memoryOf d (trajectory 0)))
    (budget : plan.rank (project d (trajectory 0)) plan.start ≤ T) :
    ∃ t < T, (step d x (trajectory t)).2 = some 0 := by
  let states := fun t => (trajectory t, summaries plan trajectory t)
  let event := fun t => (step d x (trajectory t)).2 = some 0
  let invariant := fun p : SCfg × State => plan.invariant (project d p.1) p.2 ∧
    ∀ q, (plan.clause p.2 q).holds (memoryOf d p.1)
  let rank := fun p : SCfg × State => plan.rank (project d p.1) p.2
  refine reaches_by_initial_rank states event invariant rank T ⟨initial, startRelations⟩ budget
    (fun _ good => valid.positive _ _ good.1) ?_
  intro t _ good
  let c := trajectory t
  let s := summaries plan trajectory t
  let memory := memoryOf d c
  let reads := c.workTapes.map Tape.read
  let a := selectAct d c.state (inputSymbol x c.inputPos) reads
  have controlExact : advanceControl x (project d c) a = project d (trajectory (t+1)) := by
    rw [stepEq t]
    exact advance_exact d x c (width t)
  have memoryExact : applyPatch (writePatch (project d c) a) memory = memoryOf d (trajectory (t+1)) := by
    rw [stepEq t]
    exact patch_exact d x c (width t)
  have profile : readProfile (project d c) memory = reads := profile_exact d c (width t)
  have readGuard : plan.readGuard (project d c) s reads := by
    rw [← profile]
    exact valid.guard _ _ _ good.1 (fun q _ => good.2 q)
  by_cases output : a.output = some 0
  · left
    change (step d x c).2 = some 0
    rw [step_eq_selectAct]
    exact output
  · right
    have progresses := (valid.progress _ _ reads good.1 (admissible t) readGuard).resolve_left output
    change plan.invariant (advanceControl x (project d c) a) (summaries plan trajectory (t+1)) ∧
      plan.rank (advanceControl x (project d c) a) (summaries plan trajectory (t+1)) <
        plan.rank (project d c) s at progresses
    rw [controlExact] at progresses
    refine ⟨⟨progresses.1, fun q => ?_⟩, progresses.2⟩
    have kept := valid.transfer (project d c) s reads q memory good.1 (admissible t)
      readGuard profile (fun q _ => good.2 q) output
    change (plan.clause (summaries plan trajectory (t+1)) q).holds
      (applyPatch (writePatch (project d c) a) memory) at kept
    rwa [memoryExact] at kept

theorem zero_of_relational_plan (d : Desc) (x : List ℕ) (T : ℕ) (As : Alphabets)
    (alphabetCount : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    {arity : ℕ} {State Query : Type*} (plan : Plan d arity State Query) (valid : Valid x As plan)
    (initial : plan.invariant (project d (init d)) plan.start)
    (startRelations : ∀ q, (plan.clause plan.start q).holds (fun _ => none))
    (budget : plan.rank (project d (init d)) plan.start ≤ T) :
    0 ∈ (simulate d x T).1 := by
  let trajectory := fun t => (run d x t).1
  have stepEq (t : ℕ) : trajectory (t+1) = (step d x (trajectory t)).1 := by
    simp only [trajectory, run_succ]
    rfl
  have admissible (t : ℕ) : admitted As ((trajectory t).workTapes.map Tape.read) = true :=
    reads_admitted As _ (run_tapesOK d x As alphabetCount blanks allowed t)
  have allBlank : memoryOf d (trajectory 0) = fun _ => none := by
    funext address
    obtain ⟨k, p⟩ := address
    have blank : tapeAt (init d).workTapes k.val = ⟨0, [], []⟩ := by
      simp [init, tapeAt, k.isLt]
    change cell (tapeAt (init d).workTapes k.val) p = none
    rw [blank]
    unfold cell
    split <;> rfl
  exact (mem_run_output_at d x T 0).mpr
    (zero_event_of_relational_plan d x T As plan valid trajectory stepEq (run_tapes d x) admissible
      initial (fun q => allBlank.symm ▸ startRelations q) budget)

end PvsNP.NativeRelationalSummary

theorem solution (d : Desc) (x : List ℕ) (T : ℕ) (As : Alphabets)
    (alphabetCount : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    {arity : ℕ} {State Query : Type*} (plan : Plan d arity State Query) (valid : Valid x As plan)
    (initial : plan.invariant (project d (init d)) plan.start)
    (startRelations : ∀ q, (plan.clause plan.start q).holds (fun _ => none))
    (budget : plan.rank (project d (init d)) plan.start ≤ T) :
    0 ∈ (simulate d x T).1 := by
  exact PvsNP.NativeRelationalSummary.zero_of_relational_plan d x T As alphabetCount blanks allowed
    plan valid initial startRelations budget

#print axioms solution
