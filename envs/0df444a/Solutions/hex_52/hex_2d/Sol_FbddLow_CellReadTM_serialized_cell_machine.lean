-- Prove2me | solution 1 for FbddLow.CellReadTM.serialized_cell_machine
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T09:31:20.081947+00:00
-- url     : https://prove2.me/submissions/7b3ff49c-5126-491b-bb30-685118e7742d

import Definitions.hex_13.hex_85.Def_FbddLow_CellMachineEncoding
import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace FbddLow.BitReadTM

abbrev ScanState := Option Bool × Bool

/-- Keep the first data bit whose paired selector is true. -/
def updateChoice (chosen : Option Bool) (item : Symbol) : Option Bool :=
  match chosen with
  | some b => some b
  | none => if item.2 then some item.1 else none

/-- A popped symbol advances the scan; an empty input marks the end. -/
def updateState (state : ScanState) (item : Option Symbol) : ScanState :=
  match item with
  | none => (state.1, true)
  | some pair => (updateChoice state.1 pair, false)

/-- Scan the paired input on one stack and output one tagged bit on another.
This is a machine for this primitive, not a simulation of the FBDD algorithm. -/
abbrev scanMachine : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Symbol
  Λ := Unit
  main := ()
  σ := ScanState
  initialState := (none, false)
  m _ := Turing.TM2.Stmt.pop false updateState
    (Turing.TM2.Stmt.branch Prod.snd
      (Turing.TM2.Stmt.push true (fun s => (s.1.getD false, false))
        (Turing.TM2.Stmt.load (fun _ => (none, false)) Turing.TM2.Stmt.halt))
      (Turing.TM2.Stmt.goto (fun _ => ())))

/-- A running configuration with an empty output stack. -/
def scanCfg (remaining : List Symbol) (chosen : Option Bool) : scanMachine.Cfg where
  l := some ()
  var := (chosen, false)
  stk := fun (k : Bool) => if k then [] else remaining

theorem scan_step_cons (head : Symbol) (tail : List Symbol) (chosen : Option Bool) :
    scanMachine.step (scanCfg (head :: tail) chosen) =
      some (scanCfg tail (updateChoice chosen head)) := by
  simp [Turing.FinTM2.step, scanMachine, Turing.TM2.step, Turing.TM2.stepAux,
    scanCfg, updateState]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem scan_step_nil (chosen : Option Bool) :
    scanMachine.step (scanCfg [] chosen) =
      some (Turing.haltList scanMachine [(chosen.getD false, false)]) := by
  simp [Turing.FinTM2.step, scanMachine, Turing.TM2.step, Turing.TM2.stepAux,
    scanCfg, updateState, Turing.haltList]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem scan_initial (input : List Symbol) :
    Turing.initList scanMachine input = scanCfg input none := by
  simp [Turing.initList, scanCfg, scanMachine]
  congr 1
  funext k
  cases k <;> rfl

theorem scan_loop (input : List Symbol) (chosen : Option Bool) :
    ((flip Option.bind scanMachine.step)^[input.length + 1])
        (some (scanCfg input chosen)) =
      some (Turing.haltList scanMachine
        [((input.foldl updateChoice chosen).getD false, false)]) := by
  induction input generalizing chosen with
  | nil =>
      simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, flip,
        Option.bind_some, List.foldl_nil] using scan_step_nil chosen
  | cons head tail ih =>
      simp only [List.length_cons, Nat.succ_add]
      rw [Function.iterate_succ_apply]
      change ((flip Option.bind scanMachine.step)^[tail.length + 1])
        (scanMachine.step (scanCfg (head :: tail) chosen)) = _
      rw [scan_step_cons]
      simpa only [List.foldl_cons] using ih (updateChoice chosen head)

theorem fold_choice_some (input : List Symbol) (value : Bool) :
    input.foldl updateChoice (some value) = some value := by
  induction input with
  | nil => rfl
  | cons head tail ih => simpa [List.foldl, updateChoice] using ih

theorem fold_zip_read (data index : List Bool) :
    ((data.zip index).foldl updateChoice none).getD false =
      (BinaryStorage.readTrace data index).1 := by
  induction data generalizing index with
  | nil => cases index <;> simp [BinaryStorage.readTrace]
  | cons x xs ih =>
      cases index with
      | nil => simp [BinaryStorage.readTrace]
      | cons b bs =>
          cases b with
          | false => simpa [BinaryStorage.readTrace, updateChoice] using ih bs
          | true => simp [BinaryStorage.readTrace, updateChoice, fold_choice_some]

/-- A finite stack Turing machine computes the existing bit-list read in linear
steps when its input is already the zipped data/selector stream. The cost of
forming that encoding and of the rest of the search is not included. -/
noncomputable def zippedBitReadInPolyTime :
    Turing.TM2ComputableInPolyTime
      (fun input : List Bool × List Bool => input.1.zip input.2)
      (fun result : Bool => [(result, false)])
      (fun input => (BinaryStorage.readTrace input.1 input.2).1) where
  tm := scanMachine
  inputAlphabet := Equiv.refl Symbol
  outputAlphabet := Equiv.refl Symbol
  time := Polynomial.X + 1
  outputsFun input := by
    refine { steps := (input.1.zip input.2).length + 1
             evals_in_steps := ?_
             steps_le_m := ?_ }
    · change ((flip Option.bind scanMachine.step)^[ (input.1.zip input.2).length + 1 ])
        (some (Turing.initList scanMachine (List.map id (input.1.zip input.2)))) =
        some (Turing.haltList scanMachine
          (List.map id [((BinaryStorage.readTrace input.1 input.2).1, false)]))
      have he : List.map id (input.1.zip input.2) = input.1.zip input.2 := by
        simp
      rw [he, scan_initial]
      simpa only [List.map_id, fold_zip_read] using scan_loop (input.1.zip input.2) none
    · simp

#print axioms zippedBitReadInPolyTime

end FbddLow.BitReadTM


@[expose] public section

namespace FbddLow.CellReadTM

open FbddLow.BinaryStorage
open FbddLow.BitReadTM

theorem fold_gated_false (input : List Symbol) :
    (input.map (gate false)).foldl updateChoice none = none := by
  induction input with
  | nil => rfl
  | cons head tail ih => simpa [List.foldl, gate, updateChoice] using ih

theorem map_gated_true (input : List Symbol) : input.map (gate true) = input := by
  induction input with
  | nil => rfl
  | cons head tail ih =>
      cases head
      simp [gate, ih]

/-- A final selected false bit turns the default result into an explicit
choice, so later blocks cannot override it. -/
theorem fold_default_sentinel (input : List Symbol) :
    (input ++ [(false, true)]).foldl updateChoice none =
      some ((input.foldl updateChoice none).getD false) := by
  rw [List.foldl_append]
  cases input.foldl updateChoice none <;> simp [List.foldl, updateChoice]

/-- If every encoded entry always chooses its value, the first selected
entry is exactly the list-read result, including missing-selector defaults. -/
theorem fold_taggedChoices {α : Type} [Inhabited α] (encode : α → List Symbol)
    (value : α → Bool) (hdefault : value default = false)
    (hencode : ∀ x, (encode x).foldl updateChoice none = some (value x))
    (xs : List α) (selector : List Bool) :
    ((taggedChoices encode xs selector).foldl updateChoice none).getD false =
      value (readTrace xs selector).1 := by
  induction xs generalizing selector with
  | nil => cases selector <;> simp [taggedChoices, readTrace, hdefault]
  | cons x xs ih =>
      cases selector with
      | nil => simp [taggedChoices, readTrace, hdefault]
      | cons b bs =>
          cases b with
          | false =>
              simp only [taggedChoices, List.foldl_append, fold_gated_false]
              simpa [readTrace] using ih bs
          | true =>
              simp only [taggedChoices, List.foldl_append, map_gated_true, hencode,
                fold_choice_some, Option.getD_some, readTrace, ↓reduceIte]

theorem rowSymbols_sound (row selector : List Bool) :
    (rowSymbols row selector).foldl updateChoice none =
      some (readTrace row selector).1 := by
  rw [rowSymbols, fold_default_sentinel, fold_zip_read]

theorem planeSymbols_sound (plane : List (List Bool)) (k r : List Bool) :
    (planeSymbols plane k r).foldl updateChoice none =
      some (readTrace (readTrace plane k).1 r).1 := by
  rw [planeSymbols, fold_default_sentinel]
  congr 1
  apply fold_taggedChoices (fun row => rowSymbols row r)
    (fun row => (readTrace row r).1) (by rfl)
  exact fun row => rowSymbols_sound row r

theorem cellSymbols_sound (input : Input) :
    ((cellSymbols input).foldl updateChoice none).getD false =
      (getMemoBitTrace input.table input.nodeSelector
        input.degreeSelector input.residueSelector).1 := by
  unfold cellSymbols getMemoBitTrace
  apply fold_taggedChoices
    (fun plane => planeSymbols plane input.degreeSelector input.residueSelector)
    (fun plane => (readTrace (readTrace plane input.degreeSelector).1 input.residueSelector).1)
    (by rfl)
  exact fun plane => planeSymbols_sound plane input.degreeSelector input.residueSelector

/-- A single finite-stack machine performs the entire three-level memo-cell
lookup in linear time on its already serialized input. Preparation of that
input and the remainder of FBDD search are not included. -/
noncomputable def serializedCellReadInPolyTime :
    Turing.TM2ComputableInPolyTime cellSymbols
      (fun result : Bool => [(result, false)])
      (fun input : Input => (getMemoBitTrace input.table input.nodeSelector
        input.degreeSelector input.residueSelector).1) where
  tm := scanMachine
  inputAlphabet := Equiv.refl Symbol
  outputAlphabet := Equiv.refl Symbol
  time := Polynomial.X + 1
  outputsFun input := by
    refine { steps := (cellSymbols input).length + 1
             evals_in_steps := ?_
             steps_le_m := ?_ }
    · change ((flip Option.bind scanMachine.step)^[ (cellSymbols input).length + 1 ])
        (some (Turing.initList scanMachine (List.map id (cellSymbols input)))) =
        some (Turing.haltList scanMachine
          (List.map id [((getMemoBitTrace input.table input.nodeSelector
            input.degreeSelector input.residueSelector).1, false)]))
      simp only [List.map_id, scan_initial]
      simpa only [cellSymbols_sound] using scan_loop (cellSymbols input) none
    · simp

#print axioms fold_taggedChoices
#print axioms cellSymbols_sound
#print axioms serializedCellReadInPolyTime

end FbddLow.CellReadTM

namespace FbddLow.CellReadTM

open FbddLow.BitReadTM
open FbddLow.TableSize

theorem taggedChoices_length_le {α : Type} (encode : α → List Symbol)
    (xs : List α) (selector : List Bool) :
    (taggedChoices encode xs selector).length ≤ (xs.map fun x => (encode x).length).sum := by
  induction xs generalizing selector with
  | nil => cases selector <;> simp [taggedChoices]
  | cons x xs ih =>
      cases selector with
      | nil => simp [taggedChoices]
      | cons b bs =>
          have h := ih bs
          simp only [taggedChoices, List.length_append, List.length_map,
            List.map_cons, List.sum_cons]
          omega

theorem rowSymbols_length_le (row selector : List Bool) :
    (rowSymbols row selector).length ≤ row.length + 1 := by
  simp [rowSymbols]

theorem planeSymbols_length_le (plane : List (List Bool)) (k r : List Bool) :
    (planeSymbols plane k r).length ≤ (plane.map List.length).sum + plane.length + 1 := by
  have hs : (plane.map fun row => (rowSymbols row r).length).sum ≤
      (plane.map List.length).sum + plane.length := by
    induction plane with
    | nil => simp
    | cons row rows ih =>
        have hr := rowSymbols_length_le row r
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
  have h := taggedChoices_length_le (fun row => rowSymbols row r) plane k
  simp only [planeSymbols, List.length_append, List.length_cons, List.length_nil] at *
  omega

theorem cellSymbols_length_le (input : Input) :
    (cellSymbols input).length ≤ bitCount input.table +
      (input.table.map List.length).sum + input.table.length := by
  have hs : ∀ table : List (List (List Bool)),
      (table.map fun plane =>
        (planeSymbols plane input.degreeSelector input.residueSelector).length).sum ≤
        bitCount table + (table.map List.length).sum + table.length := by
    intro table
    induction table with
    | nil => simp [bitCount]
    | cons plane planes ih =>
        have hp := planeSymbols_length_le plane input.degreeSelector input.residueSelector
        simp only [bitCount, List.map_cons, List.sum_cons, List.length_cons] at *
        omega
  have h := taggedChoices_length_le
    (fun plane => planeSymbols plane input.degreeSelector input.residueSelector)
    input.table input.nodeSelector
  exact le_trans h (hs input.table)

end FbddLow.CellReadTM

theorem solution :
    ∃ program : Turing.TM2ComputableInPolyTime FbddLow.CellReadTM.cellSymbols
      (fun result : Bool => [(result, false)])
      (fun input : FbddLow.CellReadTM.Input =>
        (FbddLow.BinaryStorage.getMemoBitTrace input.table input.nodeSelector
          input.degreeSelector input.residueSelector).1),
      program.time = Polynomial.X + 1 ∧
      ∀ input : FbddLow.CellReadTM.Input,
        (FbddLow.CellReadTM.cellSymbols input).length ≤
          FbddLow.TableSize.bitCount input.table +
            (input.table.map List.length).sum + input.table.length := by
  exact ⟨FbddLow.CellReadTM.serializedCellReadInPolyTime, rfl,
    FbddLow.CellReadTM.cellSymbols_length_le⟩

#print axioms solution
