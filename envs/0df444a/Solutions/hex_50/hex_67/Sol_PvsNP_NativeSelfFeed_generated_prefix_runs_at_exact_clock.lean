-- Prove2me | solution 1 for PvsNP.NativeSelfFeed.generated_prefix_runs_at_exact_clock
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T07:26:45.885375+00:00
-- url     : https://prove2.me/submissions/5e017699-ea7d-40f4-b766-382ab29385d1

import Definitions.hex_e4.hex_4f.Def_PvsNP_NativeSelfFeed

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Turing.MultiTapeTM.Universal PvsNP.NativeSelfFeed

namespace PvsNP.NativePrefixTransport

open Turing.MultiTapeTM.Universal

def shift (count : ℕ) (cfg : SCfg) : SCfg :=
  {cfg with inputPos := count + cfg.inputPos}

def shiftOutput (count : ℕ) (snapshot : SCfg × List ℕ) : SCfg × List ℕ :=
  (shift count snapshot.1, snapshot.2)

theorem read_prefixed (front raw : List ℕ) (pos : ℕ) (positive : 0 < pos) :
    inputSymbol (front ++ raw) (front.length + pos) = inputSymbol raw pos := by
  have offset : front.length + pos - 1 = front.length + (pos - 1) := by omega
  simp [inputSymbol, positive.ne', offset, List.drop_append]

theorem read_before_suffix (front raw : List ℕ) (pos : ℕ) (before : pos ≤ front.length) :
    inputSymbol (front ++ raw) pos = inputSymbol front pos := by
  by_cases origin : pos = 0
  · simp [inputSymbol, origin]
  have drops : pos - 1 ≤ front.length := by omega
  have nonempty : front.drop (pos-1) ≠ [] := by
    rw [ne_eq, List.drop_eq_nil_iff]
    omega
  simp only [inputSymbol, origin, if_false, List.drop_append_of_le_length drops, List.head?_append]
  cases remaining : front.drop (pos-1) with
  | nil => exact (nonempty remaining).elim
  | cons sym tail => rfl

private theorem move_shift (count pos : ℕ) (read : Option ℕ) (motion : SignType)
    (positive : 0 < pos) (forward : motion ≠ .neg) :
    moveInput (count+pos) read motion = count + moveInput pos read motion := by
  cases motion with
  | zero => rfl
  | neg => exact (forward rfl).elim
  | pos =>
    have shifted : count + pos ≠ 0 := by omega
    simp only [moveInput, positive.ne', shifted, false_or]
    split <;> omega

private def applyFound (pos : ℕ) (tapes : List Tape) (read : Option ℕ)
    (located : Option (Key × Act)) : SCfg × Option ℕ :=
  match located with
  | none => (⟨none, pos, tapes⟩, none)
  | some row =>
    (⟨row.2.state, moveInput pos read row.2.inputTape, applyTapes tapes row.2.workTapes⟩, row.2.output)

private theorem stepWith_shift (d : Desc) (count : ℕ) (cfg : SCfg) (read : Option ℕ)
    (positive : 0 < cfg.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) :
    stepWith d (shift count cfg) read =
      (shift count (stepWith d cfg read).1, (stepWith d cfg read).2) := by
  obtain ⟨control, pos, tapes⟩ := cfg
  cases control with
  | none => rfl
  | some q =>
    change 0 < pos at positive
    let key : Key := ⟨q, read, tapes.map Tape.read⟩
    let located := d.table.find? (·.1 = key)
    change applyFound (count+pos) tapes read located =
      (shift count (applyFound pos tapes read located).1, (applyFound pos tapes read located).2)
    cases found : located with
    | none => rfl
    | some row =>
      have hit : d.table.find? (·.1 = key) = some row := found
      have direction := forward row (List.mem_of_find?_eq_some hit)
      simp only [applyFound, shift, move_shift count pos read row.2.inputTape positive direction]

theorem step_shift (d : Desc) (front raw : List ℕ) (cfg : SCfg)
    (positive : 0 < cfg.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) :
    step d (front ++ raw) (shift front.length cfg) =
      (shift front.length (step d raw cfg).1, (step d raw cfg).2) := by
  rw [step_eq_stepWith d (front ++ raw), step_eq_stepWith d raw]
  change stepWith d (shift front.length cfg) (inputSymbol (front ++ raw) (front.length+cfg.inputPos)) = _
  rw [read_prefixed _ _ _ positive]
  exact stepWith_shift d _ _ _ positive forward

private theorem step_stays_positive (d : Desc) (raw : List ℕ) (cfg : SCfg)
    (positive : 0 < cfg.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) :
    0 < (step d raw cfg).1.inputPos := by
  rw [step_eq_stepWith]
  unfold stepWith
  split
  · exact positive
  · split
    · exact positive
    · rename_i row found
      have good := forward row (List.mem_of_find?_eq_some found)
      change 0 < moveInput cfg.inputPos (inputSymbol raw cfg.inputPos) row.2.inputTape
      cases direction : row.2.inputTape with
      | zero => exact positive
      | neg => exact (good direction).elim
      | pos => simp only [moveInput]; split <;> omega

/-- Once a one-way machine is at the suffix, appending the erased prefix back
only shifts its input head. Every work tape, output and elapsed tick agrees. -/
theorem iterate_shift (d : Desc) (front raw : List ℕ) (snapshot : SCfg × List ℕ)
    (positive : 0 < snapshot.1.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg)
    (ticks : ℕ) :
    (stepOut d (front ++ raw))^[ticks] (shiftOutput front.length snapshot) =
      shiftOutput front.length ((stepOut d raw)^[ticks] snapshot) := by
  induction ticks generalizing snapshot with
  | zero => rfl
  | succ ticks previous =>
    have one : stepOut d (front ++ raw) (shiftOutput front.length snapshot) =
        shiftOutput front.length (stepOut d raw snapshot) := by
      unfold stepOut shiftOutput
      rw [step_shift d front raw snapshot.1 positive forward]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one]
    exact previous _ (step_stays_positive d raw snapshot.1 positive forward)

end PvsNP.NativePrefixTransport

namespace PvsNP.NativeSelfFeed

open Turing.MultiTapeTM.Universal

open PvsNP.NativePrefixTransport

inductive Valid (d : Desc) : List Bool → ℕ → List Tape → Plan → Prop
  | nil (q : ℕ) (tapes : List Tape) : Valid d [] q tapes ⟨[], q, tapes⟩
  | cons {bit : Bool} {rest : List Bool} {q next : ℕ} {tapes : List Tape}
      {row : Row} {tail : Plan}
      (found : lookup d q tapes bit = some row) (advance : row.2.inputTape = .pos)
      (live : row.2.state = some next)
      (later : Valid d rest next (applyTapes tapes row.2.workTapes) tail) :
      Valid d (bit :: rest) q tapes {tail with rows := row :: tail.rows}

theorem collect_valid (d : Desc) {front : List Bool} {q : ℕ} {tapes : List Tape} {plan : Plan}
    (captured : collect d front q tapes = some plan) : Valid d front q tapes plan := by
  induction front generalizing q tapes plan with
  | nil =>
    have same : (⟨[], q, tapes⟩ : Plan) = plan := Option.some.inj captured
    subst plan
    exact Valid.nil q tapes
  | cons bit rest previous =>
    cases found : lookup d q tapes bit with
    | none => simp [collect, found] at captured
    | some row =>
      by_cases advance : row.2.inputTape = .pos
      · cases live : row.2.state with
        | none => simp [collect, found, advance, live] at captured
        | some next =>
          cases later : collect d rest next (applyTapes tapes row.2.workTapes) with
          | none => simp [collect, found, advance, live, later] at captured
          | some tail =>
            have same : {tail with rows := row :: tail.rows} = plan := by
              simpa [collect, found, advance, live, later] using captured
            subst plan
            exact Valid.cons found advance live (previous later)
      · have impossible : collect d (bit :: rest) q tapes = none := by
          rw [collect, found]
          change (if row.2.inputTape = .pos then _ else none) = none
          rw [if_neg advance]
        rw [impossible] at captured
        cases captured

theorem Valid.length {d : Desc} {front : List Bool} {q : ℕ} {tapes : List Tape} {plan : Plan}
    (valid : Valid d front q tapes plan) : plan.rows.length = front.length := by
  induction valid with
  | nil => rfl
  | cons _ _ _ _ previous => simp [previous]

def emit (rows : List Row) : List ℕ := rows.filterMap fun row => row.2.output

def observe (snap : SCfg × List ℕ) : List ℕ × Bool := (snap.2, snap.1.state.isNone)

private theorem source_step (d : Desc) (prior raw : List ℕ) (bit : Bool)
    (q next : ℕ) (tapes : List Tape) (out : List ℕ) (row : Row)
    (found : lookup d q tapes bit = some row) (advance : row.2.inputTape = .pos)
    (live : row.2.state = some next) :
    stepOut d (prior ++ bit.toNat :: raw) (⟨some q, prior.length+1, tapes⟩, out) =
      (⟨some next, prior.length+2, applyTapes tapes row.2.workTapes⟩,
        out ++ row.2.output.toList) := by
  have read : inputSymbol (prior ++ bit.toNat :: raw) (prior.length+1) = some bit.toNat := by
    simp [inputSymbol]
  let cfg : SCfg := ⟨some q, prior.length+1, tapes⟩
  have run : step d (prior ++ bit.toNat :: raw) cfg =
      (⟨some next, prior.length+2, applyTapes tapes row.2.workTapes⟩,row.2.output) := by
    rw [step_eq_stepWith]
    change stepWith d cfg (inputSymbol (prior ++ bit.toNat :: raw) (prior.length+1)) = _
    rw [read]
    change (match lookup d q tapes bit with
      | none => ({cfg with state := none}, none)
      | some e =>
        (⟨e.2.state, moveInput (prior.length+1) (some bit.toNat) e.2.inputTape,
          applyTapes tapes e.2.workTapes⟩, e.2.output)) = _
    rw [found]
    simp [advance, live, moveInput, Nat.add_assoc]
  unfold stepOut
  rw [show step d (prior ++ bit.toNat :: raw) ⟨some q, prior.length+1, tapes⟩ = _ from run]

theorem source_prefix {d : Desc} {front : List Bool} {q : ℕ}
    {tapes : List Tape} {plan : Plan} (valid : Valid d front q tapes plan)
    (prior raw : List ℕ) (out : List ℕ) (ticks : ℕ) (within : ticks ≤ front.length) :
    let result := (stepOut d (prior ++ front.map Bool.toNat ++ raw))^[ticks]
        (⟨some q, prior.length+1, tapes⟩, out)
    observe result = (out ++ emit (plan.rows.take ticks), false) ∧
      (ticks = front.length →
        result = (⟨some plan.target, prior.length+front.length+1, plan.tapes⟩, out ++ emit plan.rows)) := by
  induction valid generalizing prior out ticks with
  | nil q tapes =>
    have zero : ticks = 0 := by simpa using within
    subst ticks
    simp [observe, emit]
  | @cons bit rest q next tapes row tail found advance live later previous =>
    cases ticks with
    | zero => simp [observe, emit]
    | succ ticks =>
      let input := prior ++ (bit :: rest).map Bool.toNat ++ raw
      have agenda : input = (prior ++ [bit.toNat]) ++ rest.map Bool.toNat ++ raw := by
        simp [input, List.append_assoc]
      have one : stepOut d input (⟨some q, prior.length+1, tapes⟩, out) =
          (⟨some next, (prior ++ [bit.toNat]).length+1, applyTapes tapes row.2.workTapes⟩,
            out ++ row.2.output.toList) := by
        simpa [input, List.append_assoc, Nat.add_assoc] using
          source_step d prior (rest.map Bool.toNat ++ raw) bit q next tapes out row found advance live
      have okay : ticks ≤ rest.length := by simpa using within
      change observe ((stepOut d input)^[ticks+1] (⟨some q, prior.length+1, tapes⟩, out)) = _ ∧
        (ticks+1 = (bit :: rest).length → _)
      rw [Function.iterate_succ_apply, one, agenda]
      obtain ⟨seen, final⟩ := previous (prior ++ [bit.toNat]) (out ++ row.2.output.toList) ticks okay
      constructor
      · cases output : row.2.output <;> simpa [emit, output, List.append_assoc] using seen
      · intro done
        have howMany : ticks = rest.length := by simpa using done
        cases output : row.2.output <;>
          simpa [emit, output, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using final howMany

private theorem ignore_rows_of_state {rows : List Row} {key : Key}
    (avoid : ∀ row ∈ rows, row.1.state ≠ key.state) :
    rows.find? (·.1 = key) = none := by
  apply List.find?_eq_none.mpr
  intro row member
  have different : row.1 ≠ key := fun same => avoid row member (congrArg Key.state same)
  simp [different]

private theorem heldRows_state {stage dest : ℕ} {row candidate : Row}
    (member : candidate ∈ heldRows stage dest row) : candidate.1.state = stage := by
  simp [heldRows] at member
  rcases member with rfl | rfl | rfl <;> rfl

private theorem heldRows_select (stage dest : ℕ) (row : Row) (raw : List Bool) :
    (heldRows stage dest row).find?
      (·.1 = ⟨stage,inputSymbol (raw.map Bool.toNat) 1,row.1.work⟩) =
      some (⟨stage,inputSymbol (raw.map Bool.toNat) 1,row.1.work⟩,heldAction dest row) := by
  cases raw with
  | nil => simp [heldRows, inputSymbol]
  | cons b tail => cases b <;> simp [heldRows, inputSymbol]

private theorem held_step (d : Desc) (origin stage dest : ℕ) (row : Row)
    (before after : List Row) (earlier : ∀ e ∈ before, e.1.state < stage)
    (tapes : List Tape) (scans : row.1.work = tapes.map Tape.read) (raw : List Bool) (out : List ℕ) :
    stepOut (linked d origin (before ++ heldRows stage dest row ++ after))
      (raw.map Bool.toNat) (⟨some stage,1,tapes⟩, out) =
        (⟨some dest,1,applyTapes tapes row.2.workTapes⟩, out ++ row.2.output.toList) := by
  let key : Key := ⟨stage,inputSymbol (raw.map Bool.toNat) 1,row.1.work⟩
  have missing : before.find? (·.1 = key) = none :=
    ignore_rows_of_state (fun e mem => (earlier e mem).ne)
  have hit := heldRows_select stage dest row raw
  change (heldRows stage dest row).find? (·.1 = key) = some (key, heldAction dest row) at hit
  let cfg : SCfg := ⟨some stage,1,tapes⟩
  have scansKey : cfg.key (raw.map Bool.toNat) stage = key := by
    simp [cfg, key, SCfg.key, scans]
  have run : step (linked d origin (before ++ heldRows stage dest row ++ after))
      (raw.map Bool.toNat) cfg =
      (⟨some dest,1,applyTapes tapes row.2.workTapes⟩,row.2.output) := by
    unfold step
    change (match ((before ++ heldRows stage dest row ++ after) ++ d.table).find?
      (·.1 = cfg.key (raw.map Bool.toNat) stage) with
      | none => ({cfg with state := none}, none)
      | some e => (e.2.apply (raw.map Bool.toNat) cfg, e.2.output)) = _
    rw [scansKey]
    simp [List.find?_append, missing, hit, cfg, heldAction, Act.apply, moveInput]
  unfold stepOut
  rw [show step (linked d origin (before ++ heldRows stage dest row ++ after))
      (raw.map Bool.toNat) ⟨some stage,1,tapes⟩ = _ from run]

private theorem found_work {d : Desc} {q : ℕ} {tapes : List Tape} {bit : Bool} {row : Row}
    (found : lookup d q tapes bit = some row) : row.1.work = tapes.map Tape.read := by
  let key : Key := ⟨q, some bit.toNat, tapes.map Tape.read⟩
  have hit := List.find?_some (p := fun e : Row => decide (e.1 = key)) found
  have isKey : row.1 = key := of_decide_eq_true hit
  exact congrArg Key.work isKey

theorem held_prefix {d : Desc} {front : List Bool} {q : ℕ}
    {tapes : List Tape} {plan : Plan} (valid : Valid d front q tapes plan)
    (origin stage : ℕ) (before : List Row)
    (earlier : ∀ row ∈ before, row.1.state < stage)
    (raw : List Bool) (out : List ℕ) (ticks : ℕ) (within : ticks ≤ front.length) :
    let result := (stepOut (linked d origin (before ++ scriptRows plan.target stage plan.rows))
        (raw.map Bool.toNat))^[ticks] (⟨some (entry stage plan.target plan.rows),1,tapes⟩, out)
    observe result = (out ++ emit (plan.rows.take ticks), false) ∧
      (ticks = front.length → result = (⟨some plan.target,1,plan.tapes⟩, out ++ emit plan.rows)) := by
  induction valid generalizing stage before out ticks with
  | nil q tapes =>
    have zero : ticks = 0 := by simpa using within
    subst ticks
    simp [observe, emit, entry]
  | @cons bit rest q next tapes row tail found advance live later previous =>
    cases ticks with
    | zero => simp [observe, emit]
    | succ ticks =>
      let dest := entry (stage+1) tail.target tail.rows
      let prefixRows := before ++ heldRows stage dest row
      let mach := linked d origin (prefixRows ++ scriptRows tail.target (stage+1) tail.rows)
      have first : stepOut mach (raw.map Bool.toNat) (⟨some stage,1,tapes⟩, out) =
          (⟨some dest,1,applyTapes tapes row.2.workTapes⟩, out ++ row.2.output.toList) :=
        held_step d origin stage dest row before _ earlier tapes (found_work found) raw out
      have extended : ∀ e ∈ prefixRows, e.1.state < stage+1 := by
        intro e member
        rcases List.mem_append.mp member with initial | current
        · exact (earlier e initial).trans (Nat.lt_succ_self _)
        · rw [heldRows_state current]
          exact Nat.lt_succ_self _
      have okay : ticks ≤ rest.length := by simpa using within
      have sameMachine : linked d origin
          (before ++ scriptRows tail.target stage (row :: tail.rows)) = mach := by
        simp [mach, prefixRows, dest, scriptRows, List.append_assoc]
      have firstEntry : entry stage tail.target (row :: tail.rows) = stage := rfl
      dsimp only
      rw [sameMachine, firstEntry]
      change observe ((stepOut mach (raw.map Bool.toNat))^[ticks+1] (⟨some stage,1,tapes⟩, out)) = _ ∧
        (ticks+1 = (bit :: rest).length → _)
      rw [Function.iterate_succ_apply, first]
      obtain ⟨seen, final⟩ := previous (stage+1) prefixRows extended
        (out ++ row.2.output.toList) ticks okay
      constructor
      · cases output : row.2.output <;> simpa [mach, dest, emit, output, List.append_assoc] using seen
      · intro done
        have howMany : ticks = rest.length := by simpa using done
        cases output : row.2.output <;>
          simpa [mach, dest, emit, output, List.append_assoc] using final howMany

private theorem scriptRows_fresh {target stage : ℕ} {script : List Row} {row : Row}
    (member : row ∈ scriptRows target stage script) : stage ≤ row.1.state := by
  induction script generalizing stage with
  | nil => simp [scriptRows] at member
  | cons source rest previous =>
    rcases List.mem_append.mp member with here | later
    · exact (heldRows_state here).ge
    · exact (Nat.le_succ stage).trans (previous later)

theorem scriptRows_length (target stage : ℕ) (script : List Row) :
    (scriptRows target stage script).length = 3*script.length := by
  induction script generalizing stage with
  | nil => simp [scriptRows]
  | cons row rest previous =>
    simp [scriptRows, heldRows, previous]
    omega

private theorem le_list_sum {x : ℕ} {xs : List ℕ} (member : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at member
  | cons y ys previous =>
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have bound := previous later
      simp only [List.sum_cons]
      omega

private theorem fresh_target {d : Desc} {row : Row} {q : ℕ} (member : row ∈ d.table)
    (target : row.2.state = some q) : q < fresh d := by
  have bound : row.1.state+q ≤ (d.table.map fun r => r.1.state+r.2.state.getD 0).sum :=
    le_list_sum (List.mem_map.mpr ⟨row,member,by simp [target]⟩)
  unfold fresh
  omega

private theorem target_of_valid {d : Desc} {front : List Bool} {q : ℕ}
    {tapes : List Tape} {plan : Plan} (valid : Valid d front q tapes plan)
    (inside : q < fresh d) : plan.target < fresh d := by
  induction valid with
  | nil => exact inside
  | cons found _ live _ previous =>
    exact previous (fresh_target (List.mem_of_find?_eq_some found) live)

private theorem original_stays_below (d : Desc) (raw : List ℕ) (cfg : SCfg) (q : ℕ)
    (live : (step d raw cfg).1.state = some q) : q < fresh d := by
  unfold step at live
  cases control : cfg.state with
  | none => simp [control] at live
  | some state =>
    cases found : d.table.find? (·.1 = cfg.key raw state) with
    | none => simp [control, found] at live
    | some row =>
      exact fresh_target (List.mem_of_find?_eq_some found)
        (by simpa [control, found, Act.apply] using live)

private theorem linked_step (d : Desc) (origin : ℕ) (script : List Row)
    (freshSource : ∀ row ∈ script, fresh d ≤ row.1.state) (raw : List ℕ)
    (cfg : SCfg) (inside : ∀ q, cfg.state = some q → q < fresh d) :
    step (linked d origin script) raw cfg = step d raw cfg := by
  unfold step
  cases control : cfg.state with
  | none => rfl
  | some q =>
    have missing : script.find? (·.1 = cfg.key raw q) = none := by
      apply ignore_rows_of_state
      intro row member
      have high := freshSource row member
      have low := inside q control
      change row.1.state ≠ q
      omega
    simp [linked, List.find?_append, missing]

private theorem linked_suffix (d : Desc) (origin : ℕ) (script : List Row)
    (freshSource : ∀ row ∈ script, fresh d ≤ row.1.state) (raw : List ℕ)
    (snapshot : SCfg × List ℕ) (inside : ∀ q, snapshot.1.state = some q → q < fresh d)
    (ticks : ℕ) :
    (stepOut (linked d origin script) raw)^[ticks] snapshot = (stepOut d raw)^[ticks] snapshot := by
  induction ticks generalizing snapshot with
  | zero => rfl
  | succ ticks previous =>
    have one : stepOut (linked d origin script) raw snapshot = stepOut d raw snapshot := by
      unfold stepOut
      rw [linked_step d origin script freshSource raw snapshot.1 inside]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one]
    exact previous _ (fun q live => original_stays_below d raw snapshot.1 q live)

theorem feed_correct (d : Desc) (front raw : List Bool) (plan : Plan)
    (captured : collect d front d.q₀ (init d).workTapes = some plan)
    (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) (ticks : ℕ) :
    simulate (feed d front) (raw.map Bool.toNat) ticks =
      simulate d ((front ++ raw).map Bool.toNat) ticks := by
  let startup := init d
  have valid : Valid d front d.q₀ startup.workTapes plan := collect_valid d captured
  let stage := fresh d
  let origin := entry stage plan.target plan.rows
  let script := scriptRows plan.target stage plan.rows
  let derived := linked d origin script
  have loader (t : ℕ) (bound : t ≤ front.length) :=
    held_prefix valid origin stage [] (by simp) raw [] t bound
  have original (t : ℕ) (bound : t ≤ front.length) :=
    source_prefix valid [] (raw.map Bool.toNat) [] t bound
  have observedLoader (t : ℕ) (bound : t ≤ front.length) :
      observe ((stepOut derived (raw.map Bool.toNat))^[t] (init derived, [])) =
        (emit (plan.rows.take t), false) := by
    simpa [derived, script, origin, init, linked, startup] using (loader t bound).1
  have observedOriginal (t : ℕ) (bound : t ≤ front.length) :
      observe ((stepOut d ((front ++ raw).map Bool.toNat))^[t] (init d, [])) =
        (emit (plan.rows.take t), false) := by
    simpa [List.map_append, init, startup] using (original t bound).1
  have emits : feed d front = derived := by simp [feed, captured, derived, origin, script, stage, build]
  rw [emits]
  change observe ((stepOut derived (raw.map Bool.toNat))^[ticks] (init derived, [])) =
    observe ((stepOut d ((front ++ raw).map Bool.toNat))^[ticks] (init d, []))
  by_cases early : ticks ≤ front.length
  · exact (observedLoader ticks early).trans (observedOriginal ticks early).symm
  · let reached : SCfg × List ℕ := (⟨some plan.target,1,plan.tapes⟩, emit plan.rows)
    have held_ends :
        (stepOut derived (raw.map Bool.toNat))^[front.length] (init derived, []) = reached := by
      simpa [derived, script, origin, reached, init, linked, startup] using
        (loader front.length le_rfl).2 rfl
    have source_ends :
        (stepOut d ((front ++ raw).map Bool.toNat))^[front.length] (init d, []) =
          shiftOutput front.length reached := by
      simpa [List.map_append, init, shiftOutput, shift, reached, startup] using
        (original front.length le_rfl).2 rfl
    let extra := ticks-front.length
    have split : ticks = extra+front.length := by dsimp [extra]; omega
    rw [split, Function.iterate_add_apply, Function.iterate_add_apply, held_ends, source_ends]
    have inside : ∀ q, reached.1.state = some q → q < fresh d := by
      intro q live
      have eq : plan.target = q := Option.some.inj live
      have initial : d.q₀ < fresh d := by unfold fresh; omega
      exact eq ▸ target_of_valid valid initial
    have held_suffix : (stepOut derived (raw.map Bool.toNat))^[extra] reached =
        (stepOut d (raw.map Bool.toNat))^[extra] reached :=
      linked_suffix d origin script (fun _ member => scriptRows_fresh member) _ reached inside extra
    have source_suffix :
        (stepOut d ((front ++ raw).map Bool.toNat))^[extra] (shiftOutput front.length reached) =
          shiftOutput front.length ((stepOut d (raw.map Bool.toNat))^[extra] reached) := by
      simpa [List.map_append] using iterate_shift d (front.map Bool.toNat) (raw.map Bool.toNat)
        reached Nat.zero_lt_one forward extra
    rw [held_suffix, source_suffix]
    rfl

end PvsNP.NativeSelfFeed

theorem solution (d : Desc) (front raw : List Bool) (plan : Plan)
    (captured : collect d front d.q₀ (init d).workTapes = some plan)
    (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) (ticks : ℕ) :
    simulate (feed d front) (raw.map Bool.toNat) ticks =
      simulate d ((front ++ raw).map Bool.toNat) ticks := PvsNP.NativeSelfFeed.feed_correct d front raw plan captured forward ticks

#print axioms solution
