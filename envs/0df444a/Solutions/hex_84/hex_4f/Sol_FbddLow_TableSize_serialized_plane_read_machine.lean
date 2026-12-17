-- Prove2me | solution 1 for FbddLow.TableSize.serialized_plane_read_machine
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T08:43:07.631821+00:00
-- url     : https://prove2.me/submissions/1334a3a6-d119-4731-93d3-8d1a7bf27054

import Definitions.hex_8b.hex_a1.Def_FbddLow_RowMachineEncoding
import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace FbddLow.RowReadTM

variable {τ : Type} [Fintype τ] [Inhabited τ]

abbrev ScanState (τ : Type) := Bool × Bool × Option τ × Bool

def advance (chosen copying : Bool) (item : Symbol τ) : Bool × Bool × Option τ :=
  match item with
  | (none, some b) => (chosen || b, !chosen && b, none)
  | (some x, none) => (chosen, copying, if copying then some x else none)
  | _ => (chosen, copying, none)

def updateState (state : ScanState τ) (item : Option (Symbol τ)) : ScanState τ :=
  match item with
  | none => (state.1, state.2.1, none, true)
  | some value =>
      let v := advance state.1 state.2.1 value
      (v.1, v.2.1, v.2.2, false)

def prependOutput (output : Option τ) (rev : List τ) : List τ :=
  match output with
  | none => rev
  | some x => x :: rev

/-- A finite-stack transducer for copying the first selected serialized row.
A marker `(none, some b)` starts a row and contains its selector; a data token
`(some x, none)` belongs to the current row. -/
abbrev machine (τ : Type) [Fintype τ] [Inhabited τ] : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Symbol τ
  Λ := Bool
  main := false
  σ := ScanState τ
  initialState := (false, false, none, false)
  m label := if label then
    Turing.TM2.Stmt.pop true
      (fun _ item => (false, false, item.bind Prod.fst, false))
      (Turing.TM2.Stmt.branch (fun s => s.2.2.1.isSome)
        (Turing.TM2.Stmt.push false (fun s => tag (s.2.2.1.getD default))
          (Turing.TM2.Stmt.load (fun _ => (false, false, none, false))
            (Turing.TM2.Stmt.goto (fun _ => true))))
        (Turing.TM2.Stmt.load (fun _ => (false, false, none, false)) Turing.TM2.Stmt.halt))
  else
    Turing.TM2.Stmt.pop false updateState
      (Turing.TM2.Stmt.branch (fun s => s.2.2.2)
        (Turing.TM2.Stmt.load (fun _ => (false, false, none, false))
          (Turing.TM2.Stmt.goto (fun _ => true)))
        (Turing.TM2.Stmt.branch (fun s => s.2.2.1.isSome)
          (Turing.TM2.Stmt.push true (fun s => tag (s.2.2.1.getD default))
            (Turing.TM2.Stmt.load (fun s => (s.1, s.2.1, none, false))
              (Turing.TM2.Stmt.goto (fun _ => false))))
          (Turing.TM2.Stmt.goto (fun _ => false))))

def scanCfg (input : List (Symbol τ)) (chosen copying : Bool) (rev : List τ) :
    (machine τ).Cfg where
  l := some false
  var := (chosen, copying, none, false)
  stk := fun (k : Bool) => if k then rev.map tag else input

def reverseCfg (out rev : List τ) : (machine τ).Cfg where
  l := some true
  var := (false, false, none, false)
  stk := fun (k : Bool) => if k then rev.map tag else out.map tag

theorem scan_step_cons (item : Symbol τ) (tail : List (Symbol τ))
    (chosen copying : Bool) (rev : List τ) :
    (machine τ).step (scanCfg (item :: tail) chosen copying rev) =
      some (scanCfg tail (advance chosen copying item).1 (advance chosen copying item).2.1
        (prependOutput (advance chosen copying item).2.2 rev)) := by
  rcases item with ⟨first, second⟩
  cases first <;> cases second <;> cases chosen <;> cases copying <;>
    simp [Turing.FinTM2.step, machine, Turing.TM2.step, Turing.TM2.stepAux,
      scanCfg, updateState, advance, prependOutput, tag]
  all_goals
    congr 2
    funext k
    cases k <;> simp [Function.update]

theorem scan_step_nil (chosen copying : Bool) (rev : List τ) :
    (machine τ).step (scanCfg [] chosen copying rev) = some (reverseCfg [] rev) := by
  simp [Turing.FinTM2.step, machine, Turing.TM2.step, Turing.TM2.stepAux,
    scanCfg, reverseCfg, updateState]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem reverse_step_cons (out : List τ) (x : τ) (rest : List τ) :
    (machine τ).step (reverseCfg out (x :: rest)) = some (reverseCfg (x :: out) rest) := by
  simp [Turing.FinTM2.step, machine, Turing.TM2.step, Turing.TM2.stepAux, reverseCfg, tag]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem reverse_step_nil (out : List τ) :
    (machine τ).step (reverseCfg out []) =
      some (Turing.haltList (machine τ) (out.map tag)) := by
  simp [Turing.FinTM2.step, machine, Turing.TM2.step, Turing.TM2.stepAux,
    reverseCfg, Turing.haltList]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem initial_cfg (input : List (Symbol τ)) :
    Turing.initList (machine τ) input = scanCfg input false false [] := by
  simp [Turing.initList, scanCfg, machine]
  congr 1
  funext k
  cases k <;> rfl

theorem reverse_loop (out rev : List τ) :
    ((flip Option.bind (machine τ).step)^[rev.length + 1]) (some (reverseCfg out rev)) =
      some (Turing.haltList (machine τ) ((rev.reverse ++ out).map tag)) := by
  induction rev generalizing out with
  | nil =>
      simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, flip,
        Option.bind_some, List.reverse_nil, List.nil_append] using reverse_step_nil out
  | cons x rest ih =>
      simp only [List.length_cons, Nat.succ_add]
      rw [Function.iterate_succ_apply]
      change ((flip Option.bind (machine τ).step)^[rest.length + 1])
        ((machine τ).step (reverseCfg out (x :: rest))) = _
      rw [reverse_step_cons]
      simpa [List.reverse_cons, List.append_assoc] using ih (x :: out)

def extract : List (Symbol τ) → Bool → Bool → List τ
  | [], _, _ => []
  | head :: tail, chosen, copying =>
      let v := advance chosen copying head
      v.2.2.toList ++ extract tail v.1 v.2.1

def runSteps : List (Symbol τ) → Bool → Bool → ℕ → ℕ
  | [], _, _, len => len + 2
  | head :: tail, chosen, copying, len =>
      let v := advance chosen copying head
      (runSteps tail v.1 v.2.1 (len + v.2.2.toList.length)).succ

omit [Fintype τ] [Inhabited τ] in
theorem runSteps_bound (input : List (Symbol τ)) (chosen copying : Bool) (len : ℕ) :
    runSteps input chosen copying len ≤ 2 * input.length + len + 2 := by
  induction input generalizing chosen copying len with
  | nil => simp [runSteps]
  | cons item tail ih =>
      simp only [runSteps, List.length_cons]
      have h := ih (advance chosen copying item).1 (advance chosen copying item).2.1
        (len + (advance chosen copying item).2.2.toList.length)
      cases hx : (advance chosen copying item).2.2 <;> simp [hx] at h ⊢ <;> omega

theorem scan_loop (input : List (Symbol τ)) (chosen copying : Bool) (rev : List τ) :
    ((flip Option.bind (machine τ).step)^[runSteps input chosen copying rev.length])
        (some (scanCfg input chosen copying rev)) =
      some (Turing.haltList (machine τ) ((rev.reverse ++ extract input chosen copying).map tag)) := by
  induction input generalizing chosen copying rev with
  | nil =>
      simp only [runSteps]
      rw [show rev.length + 2 = (rev.length + 1).succ by omega]
      rw [Function.iterate_succ_apply]
      change ((flip Option.bind (machine τ).step)^[rev.length + 1])
        ((machine τ).step (scanCfg [] chosen copying rev)) = _
      rw [scan_step_nil]
      simpa [extract] using reverse_loop [] rev
  | cons item tail ih =>
      simp only [runSteps]
      rw [Function.iterate_succ_apply]
      change ((flip Option.bind (machine τ).step)^[runSteps tail (advance chosen copying item).1
        (advance chosen copying item).2.1
        (rev.length + (advance chosen copying item).2.2.toList.length)])
        ((machine τ).step (scanCfg (item :: tail) chosen copying rev)) = _
      rw [scan_step_cons]
      have h := ih (advance chosen copying item).1 (advance chosen copying item).2.1
        (prependOutput (advance chosen copying item).2.2 rev)
      cases hx : (advance chosen copying item).2.2 <;>
        simpa [hx, prependOutput, extract, List.reverse_cons, List.append_assoc] using h

/-- The row-selector transducer runs in linear steps on an already serialized
stream. This machine alone does not simulate the complete FBDD search. -/
noncomputable def serializedRowReadInPolyTime :
    Turing.TM2ComputableInPolyTime
      (fun input : List (Symbol τ) => input)
      (fun output : List τ => output.map tag)
      (fun input => extract input false false) where
  tm := machine τ
  inputAlphabet := Equiv.refl (Symbol τ)
  outputAlphabet := Equiv.refl (Symbol τ)
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    refine { steps := runSteps input false false 0
             evals_in_steps := ?_
             steps_le_m := ?_ }
    · change ((flip Option.bind (machine τ).step)^[runSteps input false false 0])
        (some (Turing.initList (machine τ) (List.map id input))) =
        some (Turing.haltList (machine τ) (List.map id ((extract input false false).map tag)))
      have he : List.map id input = input := by simp
      rw [he, initial_cfg]
      simpa only [List.map_id, List.length_nil, List.reverse_nil, List.nil_append] using
        scan_loop input false false []
    · have h := runSteps_bound input false false 0
      simpa using h

/- A serialized selection input is bounded by the complete encoded table
plus one marker per row; the construction cost is not included. -/
omit [Fintype τ] [Inhabited τ] in
theorem encodeRows_length_le {α : Type} (encode : α → List τ)
    (rows : List α) (selectors : List Bool) :
    (encodeRows encode rows selectors).length ≤
      rows.length + (rows.map fun row => (encode row).length).sum := by
  induction rows generalizing selectors with
  | nil => simp [encodeRows]
  | cons row rows ih =>
      cases selectors with
      | nil => simp [encodeRows]
      | cons b selectors =>
          simp only [encodeRows, List.length_cons, List.length_append, List.length_map,
            List.map_cons, List.sum_cons]
          have h := ih selectors
          omega

omit [Fintype τ] [Inhabited τ] in
theorem extract_tags (xs : List τ) (tail : List (Symbol τ)) (chosen copying : Bool) :
    extract (xs.map tag ++ tail) chosen copying =
      (if copying then xs else []) ++ extract tail chosen copying := by
  induction xs with
  | nil => cases copying <;> simp
  | cons x xs ih =>
      cases copying <;> simp [extract, advance, tag, ih]

omit [Fintype τ] [Inhabited τ] in
theorem extract_already_chosen (input : List (Symbol τ)) :
    extract input true false = [] := by
  induction input with
  | nil => rfl
  | cons item tail ih =>
      rcases item with ⟨first, second⟩
      cases first <;> cases second <;> simp [extract, advance, ih]

omit [Fintype τ] [Inhabited τ] in
theorem extract_rows_after_choice {α : Type} (encode : α → List τ)
    (rows : List α) (selectors : List Bool) :
    extract (encodeRows encode rows selectors) true true = [] := by
  cases rows <;> cases selectors <;>
    simp [encodeRows, extract, advance, extract_already_chosen]

/- Serialized row selection computes the same value as `readTrace`; the
encoding of the default value must be empty. -/
omit [Fintype τ] [Inhabited τ] in
theorem extract_encodeRows {α : Type} [Inhabited α]
    (encode : α → List τ) (hdefault : encode default = [])
    (rows : List α) (selectors : List Bool) :
    extract (encodeRows encode rows selectors) false false =
      encode (BinaryStorage.readTrace rows selectors).1 := by
  induction rows generalizing selectors with
  | nil => cases selectors <;> simp [encodeRows, extract, BinaryStorage.readTrace, hdefault]
  | cons row rows ih =>
      cases selectors with
      | nil => simp [encodeRows, extract, BinaryStorage.readTrace, hdefault]
      | cons b selectors =>
          cases b with
          | false =>
              simpa [encodeRows, extract, advance, extract_tags, BinaryStorage.readTrace] using
                ih selectors
          | true =>
              simp [encodeRows, extract, advance, extract_tags, BinaryStorage.readTrace,
                extract_rows_after_choice]

/-- Selecting and copying a row has a linear-time finite-stack-machine
implementation in the size of its already serialized input. Constructing that
input is not included. -/
noncomputable def serializedReadTraceInPolyTime {α : Type} [Inhabited α]
    (encode : α → List τ) (hdefault : encode default = []) :
    Turing.TM2ComputableInPolyTime
      (fun input : List α × List Bool => encodeRows encode input.1 input.2)
      (fun result : α => (encode result).map tag)
      (fun input => (BinaryStorage.readTrace input.1 input.2).1) where
  tm := machine τ
  inputAlphabet := Equiv.refl (Symbol τ)
  outputAlphabet := Equiv.refl (Symbol τ)
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    simpa [serializedRowReadInPolyTime, extract_encodeRows encode hdefault] using
      (serializedRowReadInPolyTime (τ := τ)).outputsFun (encodeRows encode input.1 input.2)

#print axioms serializedReadTraceInPolyTime
#print axioms serializedRowReadInPolyTime
#print axioms extract_encodeRows
#print axioms encodeRows_length_le

end FbddLow.RowReadTM

theorem solution :
    ∃ program : Turing.TM2ComputableInPolyTime
      (fun input : List (List (List Bool)) × List Bool =>
        FbddLow.RowReadTM.encodeRows FbddLow.TableSize.encodePlane input.1 input.2)
      (fun result : List (List Bool) =>
        (FbddLow.TableSize.encodePlane result).map FbddLow.RowReadTM.tag)
      (fun input => (FbddLow.BinaryStorage.readTrace input.1 input.2).1),
      program.time = 2 * Polynomial.X + 2 := by
  exact ⟨FbddLow.RowReadTM.serializedReadTraceInPolyTime
    (τ := Option Bool) FbddLow.TableSize.encodePlane (by rfl), rfl⟩

#print axioms solution
