-- Prove2me | solution 1 for QSampVerif.resampler_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:42:25.155868+00:00
-- url     : https://prove2.me/submissions/bcd06b79-dfd0-4235-9ab6-1566484ee92e

import Definitions.hex_e0.hex_66.Def_QSampVerif_Resampler

set_option autoImplicit false

namespace QSampVerif
namespace ResamplerCompiler

open QAlgorithms.Complexity StateTransition Turing Turing.TM2

inductive Stack where
  | input | output | reversedOutput | width | rowWidth | rows | flag | circuit | wires | scratch
  deriving DecidableEq

inductive Job where
  | clearInput | emitWidth | emitRow | restoreRow | reverseCircuit | copyCircuit | emitFlag
  | reverseWires | copyWires | clearRowWidth | reverseOutput
  deriving DecidableEq

inductive Label where
  | scanWidth | scanCircuit | scanWires | finishField | startRow | finishRow | halt
  | loop (job : Job)
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .output, .reversedOutput, .width, .rowWidth, .rows, .flag, .circuit, .wires, .scratch}
  complete x := by cases x <;> decide

private instance : Fintype Job where
  elems := {.clearInput, .emitWidth, .emitRow, .restoreRow, .reverseCircuit, .copyCircuit, .emitFlag,
    .reverseWires, .copyWires, .clearRowWidth, .reverseOutput}
  complete x := by cases x <;> decide

private instance : Fintype Label where
  elems := {Label.scanWidth, .scanCircuit, .scanWires, .finishField, .startRow, .finishRow, .halt} ∪
    Finset.univ.image Label.loop
  complete x := by cases x <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Label (Option Bool)
private abbrev Stacks := Stack → List Bool

private def jump (label : Label) : Stmt := .load (fun _ => none) (.goto fun _ => label)

private def write (letters : List (Stack × Bool)) (tail : Stmt) : Stmt :=
  letters.foldr (fun (stack, bit) tail => .push stack (fun _ => bit) tail) tail

private def deposit (letters : List (Stack × Bool)) (S : Stacks) : Stacks :=
  letters.foldl (fun S (stack, bit) => Function.update S stack (bit :: S stack)) S

private theorem stepAux_write (letters : List (Stack × Bool)) (tail : Stmt)
    (state : Option Bool) (S : Stacks) :
    stepAux (write letters tail) state S = stepAux tail state (deposit letters S) := by
  induction letters generalizing S with
  | nil => rfl
  | cons letter letters ih =>
    rcases letter with ⟨stack, bit⟩
    simp only [write, List.foldr_cons, stepAux.eq_1, deposit, List.foldl_cons]
    exact ih _

private def onPop (stack : Stack) (present : Bool → Stmt) (absent : Stmt) : Stmt :=
  .pop stack (fun _ result => result) (.branch Option.isSome
    (.branch (Option.getD · false) (present true) (present false)) absent)

private def jobSource : Job → Stack
  | .clearInput => .input
  | .emitWidth => .width
  | .emitRow => .rowWidth
  | .restoreRow => .scratch
  | .reverseCircuit => .circuit
  | .copyCircuit => .scratch
  | .emitFlag => .flag
  | .reverseWires => .wires
  | .copyWires => .scratch
  | .clearRowWidth => .rowWidth
  | .reverseOutput => .reversedOutput

private def jobWrites : Job → Bool → List (Stack × Bool)
  | .clearInput, _ | .clearRowWidth, _ => []
  | .emitWidth, _ | .emitFlag, _ => List.replicate 2 (.reversedOutput, true)
  | .emitRow, b => (.scratch, b) :: List.replicate 4 (.reversedOutput, true)
  | .restoreRow, b => [(.rowWidth, b)]
  | .reverseCircuit, b | .reverseWires, b => [(.scratch, b)]
  | .copyCircuit, b | .copyWires, b => [(.reversedOutput, b)]
  | .reverseOutput, b => [(.output, b)]

private def jobDone : Job → Stmt
  | .clearInput => jump (.loop .emitWidth)
  | .emitWidth => write [(.reversedOutput, false)] (jump .startRow)
  | .emitRow => jump (.loop .restoreRow)
  | .restoreRow => jump .finishRow
  | .reverseCircuit => jump (.loop .copyCircuit)
  | .copyCircuit => jump (.loop .emitFlag)
  | .emitFlag => write [(.reversedOutput, false)] (jump (.loop .reverseWires))
  | .reverseWires => jump (.loop .copyWires)
  | .copyWires => jump (.loop .clearRowWidth)
  | .clearRowWidth => jump (.loop .reverseOutput)
  | .reverseOutput => jump .halt

private def scanField (label : Label) (writes : Bool → List (Stack × Bool)) (done : Stmt) : Stmt :=
  onPop .input (fun marker =>
    if marker then onPop .input (fun b => write (writes b) (jump label)) done else done) done

private def program : Label → Stmt
  | .scanWidth => scanField .scanWidth (fun _ => [(.width, true), (.rowWidth, true), (.flag, true)])
      (jump .scanCircuit)
  | .scanCircuit => scanField .scanCircuit (fun bit => [(.circuit, true), (.circuit, bit)])
      (write [(.circuit, false)] (jump .scanWires))
  | .scanWires => scanField .scanWires (fun bit => [(.wires, true), (.wires, bit)] ++
      if bit then [] else [(.width, true), (.rows, true)]) (jump .finishField)
  | .finishField => write [(.wires, false), (.width, true), (.rows, true)] (jump (.loop .clearInput))
  | .startRow => onPop .rows (fun _ => jump (.loop .emitRow))
      (write [(.reversedOutput, false)] (jump (.loop .reverseCircuit)))
  | .finishRow => write [(.rowWidth, true), (.reversedOutput, true), (.reversedOutput, false)]
      (jump .startRow)
  | .halt => .load (fun _ => none) .halt
  | .loop job => onPop (jobSource job) (fun b => write (jobWrites job b) (jump (.loop job)))
      (jobDone job)

private def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .scanWidth
  σ := Option Bool
  initialState := none
  m := program

private abbrev Cfg := machine.Cfg

private def config (label : Label) (S : Stacks) : Cfg := ⟨some label, none, S⟩

private theorem stepAux_jump (label : Label) (state : Option Bool) (S : Stacks) :
    stepAux (jump label) state S = config label S := rfl

private theorem stepAux_onPop (stack : Stack) (present : Bool → Stmt) (absent : Stmt)
    (state : Option Bool) (S : Stacks) :
    stepAux (onPop stack present absent) state S =
      match S stack with
      | [] => stepAux absent none S
      | b :: tail => stepAux (present b) (some b) (Function.update S stack tail) := by
  cases hs : S stack with
  | nil =>
    simp [onPop, hs, show Function.update S stack [] = S by rw [← hs, Function.update_eq_self]]
  | cons b tail => cases b <;> simp [onPop, hs]

private def oneStep {f : Cfg → Option Cfg} {a b : Cfg} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

private theorem step_loop (job : Job) (S : Stacks) :
    machine.step (config (.loop job) S) = some
      (match S (jobSource job) with
      | [] => stepAux (jobDone job) none S
      | b :: tail => config (.loop job) (deposit (jobWrites job b)
          (Function.update S (jobSource job) tail))) := by
  change some (stepAux (program (.loop job)) none S) = _
  rw [program, stepAux_onPop]
  split
  · rfl
  · rw [stepAux_write, stepAux_jump]
    rfl

private theorem deposit_append (first second : List (Stack × Bool)) (S : Stacks) :
    deposit (first ++ second) S = deposit second (deposit first S) :=
  List.foldl_append

private theorem deposit_apply (letters : List (Stack × Bool)) (S : Stacks) (stack : Stack) :
    deposit letters S stack =
      (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse ++ S stack := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨k, b⟩
    change deposit letters (Function.update S k (b :: S k)) stack = _
    rw [ih]
    by_cases h : stack = k
    · subst k
      simp [List.append_assoc]
    · simp [h, Ne.symm h]

private theorem deposit_source (job : Job) (bit : Bool) (S : Stacks) :
    deposit (jobWrites job bit) S (jobSource job) = S (jobSource job) := by
  cases job <;> cases bit <;> simp [deposit_apply, jobWrites, jobSource]

private theorem deposit_set_source (job : Job) (bit : Bool) (S : Stacks)
    (old new : List Bool) :
    Function.update (deposit (jobWrites job bit) (Function.update S (jobSource job) old))
        (jobSource job) new =
      deposit (jobWrites job bit) (Function.update S (jobSource job) new) := by
  funext stack
  by_cases h : stack = jobSource job
  · subst stack
    simp [deposit_source]
  · simp [deposit_apply, h]

private def loopExecution (job : Job) (bytes : List Bool) (S : Stacks)
    (hS : S (jobSource job) = bytes) :
    EvalsToInTime machine.step (config (.loop job) S)
      (some (stepAux (jobDone job) none
        (deposit (bytes.flatMap (jobWrites job)) (Function.update S (jobSource job) []))))
      (bytes.length + 1) := by
  induction bytes generalizing S with
  | nil =>
    have hUpdate : Function.update S (jobSource job) [] = S := by
      rw [← hS, Function.update_eq_self]
    apply oneStep
    rw [step_loop, hS]
    simp only [List.flatMap_nil, deposit, List.foldl_nil, hUpdate]
  | cons bit bytes ih =>
    let S' := deposit (jobWrites job bit) (Function.update S (jobSource job) bytes)
    have hS' : S' (jobSource job) = bytes := by simp [S', deposit_source]
    have hStep : machine.step (config (.loop job) S) = some (config (.loop job) S') := by
      rw [step_loop, hS]
    have h := EvalsToInTime.trans _ _ _ _ _ _ (oneStep hStep) (ih S' hS')
    simpa only [S', List.flatMap_cons, deposit_append, deposit_set_source, List.length_cons] using h


private def splitField : Str → Str × Str
  | true :: bit :: remainder =>
      let (bits, next) := splitField remainder
      (bit :: bits, next)
  | false :: remainder => ([], remainder)
  | _ => ([], [])

private theorem splitField_selfDelim (bits remainder : Str) :
    splitField (selfDelim bits ++ remainder) = (bits, remainder) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    change splitField (true :: bit :: (selfDelim bits ++ remainder)) = _
    simp [splitField, ih]

private theorem splitField_length (input : Str) :
    (splitField input).1.length + (splitField input).2.length ≤ input.length := by
  fun_induction splitField <;> (simp_all <;> omega)

private theorem deposit_overwrite {letters : List (Stack × Bool)} {source : Stack}
    (hSource : ∀ S : Stacks, deposit letters S source = S source)
    (S : Stacks) (old new : List Bool) :
    Function.update (deposit letters (Function.update S source old)) source new =
      deposit letters (Function.update S source new) := by
  funext stack
  by_cases h : stack = source
  · subst stack
    rw [Function.update_self, hSource, Function.update_self]
  · simp [deposit_apply, h]

private def scanNext (label next : Label) (writes : Bool → List (Stack × Bool))
    (finish : List (Stack × Bool)) (S : Stacks) : Str → Cfg
  | true :: bit :: rest => config label (deposit (writes bit) (Function.update S .input rest))
  | false :: rest => config next (deposit finish (Function.update S .input rest))
  | _ => config next (deposit finish (Function.update S .input []))

private theorem step_scan (label next : Label) (writes : Bool → List (Stack × Bool))
    (finish : List (Stack × Bool))
    (hProgram : program label = scanField label writes (write finish (jump next)))
    (S : Stacks) (input : Str) (h : S .input = input) :
    machine.step (config label S) = some (scanNext label next writes finish S input) := by
  change some (stepAux (program label) none S) = _
  rw [hProgram, scanField, stepAux_onPop, h]
  cases input with
  | nil =>
    have hUpdate : Function.update S Stack.input [] = S := by
      rw [← h, Function.update_eq_self]
    simp only [scanNext, stepAux_write, stepAux_jump, hUpdate]
    rfl
  | cons marker rest =>
    cases marker with
    | false =>
      simp only [scanNext, Bool.false_eq_true, if_false, stepAux_write, stepAux_jump]
      rfl
    | true =>
      cases rest with
      | nil =>
        simp only [scanNext, if_true, stepAux_onPop, Function.update_self, stepAux_write, stepAux_jump]
        rfl
      | cons bit rest =>
        simp only [scanNext, if_true, stepAux_onPop, Function.update_self, Function.update_idem,
          stepAux_write, stepAux_jump]
        rfl

private def scanExecution (label next : Label) (writes : Bool → List (Stack × Bool))
    (finish : List (Stack × Bool))
    (hProgram : program label = scanField label writes (write finish (jump next)))
    (hWrites : ∀ (bit : Bool) (S : Stacks), deposit (writes bit) S .input = S .input)
    (S : Stacks) (input : Str) (h : S .input = input) :
    EvalsToInTime machine.step (config label S)
      (some (config next (deposit finish (deposit ((splitField input).1.flatMap writes)
        (Function.update S .input (splitField input).2)))))
      ((splitField input).1.length + 1) := by
  cases input with
  | nil =>
    apply oneStep
    rw [step_scan label next writes finish hProgram S [] h]
    rfl
  | cons marker rest =>
    cases marker with
    | false =>
      apply oneStep
      rw [step_scan label next writes finish hProgram S _ h]
      rfl
    | true =>
      cases rest with
      | nil =>
        apply oneStep
        rw [step_scan label next writes finish hProgram S _ h]
        rfl
      | cons bit rest =>
        let S' := deposit (writes bit) (Function.update S .input rest)
        have hS' : S' .input = rest := by
          simp [S', hWrites]
        have hStep : machine.step (config label S) = some (config label S') := by
          rw [step_scan label next writes finish hProgram S _ h]
          exact rfl
        have hNext := scanExecution label next writes finish hProgram hWrites S' rest hS'
        have hBoth := EvalsToInTime.trans _ _ _ _ _ _ (oneStep hStep) hNext
        simpa only [S', splitField, List.flatMap_cons, deposit_append, List.length_cons,
          deposit_overwrite (hWrites bit)] using hBoth
termination_by input.length
decreasing_by simp_all


private theorem deposit_flatMap_apply (bytes : Str) (writes : Bool → List (Stack × Bool))
    (S : Stacks) (stack : Stack) :
    deposit (bytes.flatMap writes) S stack =
      (bytes.flatMap fun b => (writes b).filterMap
        (fun (k, bit) => if k = stack then some bit else none)).reverse ++ S stack := by
  rw [deposit_apply, List.filterMap_flatMap]

private theorem flatMap_repeat (bytes : Str) (k : ℕ) (bit : Bool) :
    (bytes.flatMap fun _ => List.replicate k bit) = List.replicate (k * bytes.length) bit := by
  induction bytes with
  | nil => simp
  | cons b bytes ih =>
    simp only [List.flatMap_cons, ih, List.length_cons, Nat.mul_succ]
    rw [List.replicate_append_replicate, add_comm]

private theorem flatMap_false (bytes : Str) :
    (bytes.flatMap fun b => if b then [] else [true]) =
      List.replicate (bytes.count false) true := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    cases b <;> simp [ih, List.replicate_succ]

private def rowCode (n : ℕ) : Str := List.replicate (4 * n) true ++ [true, false]

private def rowsCode (n : ℕ) : ℕ → Str
  | 0 => []
  | rows + 1 => rowCode n ++ rowsCode (n + 1) rows

private theorem padEnc_unary (n : ℕ) : padEnc (unary n) = List.replicate (2 * n) true := by
  rw [padEnc, unary, List.flatMap_replicate]
  change (List.replicate n (List.replicate 2 true)).flatten = _
  rw [List.flatten_replicate_replicate, Nat.mul_comm]

private theorem padEnc_append (a b : Str) : padEnc (a ++ b) = padEnc a ++ padEnc b :=
  List.flatMap_append

private theorem rowCode_eq (n : ℕ) : rowCode n = padEnc (selfDelim (unary n)) := by
  change rowCode n = padEnc (padEnc (unary n) ++ [false])
  rw [padEnc_append]
  change rowCode n = padEnc (padEnc (unary n)) ++ [true, false]
  rw [padEnc_unary]
  change rowCode n = padEnc (unary (2 * n)) ++ [true, false]
  rw [padEnc_unary, rowCode, show 2 * (2 * n) = 4 * n by omega]

private theorem tup_cons (a : Str) (rest : List Str) : tup (a :: rest) = selfDelim a ++ tup rest :=
  rfl

private theorem rowsCode_eq (n rows : ℕ) :
    rowsCode n rows =
      padEnc (tup (List.ofFn fun j : Fin rows => unary (n + j.val))) := by
  induction rows generalizing n with
  | zero => rfl
  | succ rows ih =>
    simp only [rowsCode, List.ofFn_succ, Fin.val_zero, Nat.add_zero, tup_cons, padEnc_append,
      rowCode_eq, ih, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]

private def setStack (S : Stacks) (stack : Stack) (data : Str) : Stacks :=
  Function.update S stack data

private theorem step_startRow_empty (S : Stacks) (h : S .rows = []) :
    machine.step (config .startRow S) =
      some (config (.loop .reverseCircuit)
        (setStack S .reversedOutput (false :: S .reversedOutput))) := by
  change some (stepAux (program .startRow) none S) = _
  rw [program, stepAux_onPop, h, stepAux_write, stepAux_jump]
  rfl

private theorem step_startRow_cons (S : Stacks) (bytes : Str) (h : S .rows = true :: bytes) :
    machine.step (config .startRow S) =
      some (config (.loop .emitRow) (setStack S .rows bytes)) := by
  change some (stepAux (program .startRow) none S) = _
  rw [program, stepAux_onPop, h]
  rfl

private theorem step_finishRow (S : Stacks) :
    machine.step (config .finishRow S) =
      some (config .startRow
        (setStack (setStack S .rowWidth (true :: S .rowWidth)) .reversedOutput
          (false :: true :: S .reversedOutput))) := by
  change some (stepAux (program .finishRow) none S) = _
  rw [program, stepAux_write, stepAux_jump]
  have h : deposit [(.rowWidth, true), (.reversedOutput, true), (.reversedOutput, false)] S =
      setStack (setStack S .rowWidth (true :: S .rowWidth)) .reversedOutput
        (false :: true :: S .reversedOutput) := by
    funext stack
    cases stack <;> simp [deposit, setStack]
  rw [h]
  rfl

private def emitRowExecution (S : Stacks) (n : ℕ) (hWidth : S .rowWidth = List.replicate n true)
    (hScratch : S .scratch = []) :
    EvalsToInTime machine.step (config (.loop .emitRow) S)
      (some (config (.loop .restoreRow)
        (setStack (setStack (setStack S .rowWidth []) .scratch (List.replicate n true))
          .reversedOutput (List.replicate (4 * n) true ++ S .reversedOutput)))) (n + 1) := by
  have h := loopExecution .emitRow (List.replicate n true) S hWidth
  let S' := deposit ((List.replicate n true).flatMap (jobWrites .emitRow)) (setStack S .rowWidth [])
  change EvalsToInTime machine.step (config (.loop .emitRow) S)
    (some (config (.loop .restoreRow) S')) _ at h
  rw [List.length_replicate] at h
  have hS' : S' = setStack (setStack (setStack S .rowWidth []) .scratch (List.replicate n true))
      .reversedOutput (List.replicate (4 * n) true ++ S .reversedOutput) := by
    funext stack
    cases stack <;>
      simp [S', setStack, deposit_flatMap_apply, jobWrites, hScratch]
    change ((List.replicate n true).flatMap fun _ => List.replicate 4 true).reverse = _
    rw [flatMap_repeat, List.length_replicate, List.reverse_replicate]
  rw [hS'] at h
  exact h

private def restoreRowExecution (S : Stacks) (n : ℕ)
    (hRow : S .rowWidth = []) (hScratch : S .scratch = List.replicate n true) :
    EvalsToInTime machine.step (config (.loop .restoreRow) S)
      (some (config .finishRow (setStack (setStack S .scratch []) .rowWidth
        (List.replicate n true)))) (n + 1) := by
  have h := loopExecution .restoreRow (List.replicate n true) S hScratch
  let S' := deposit ((List.replicate n true).flatMap (jobWrites .restoreRow)) (setStack S .scratch [])
  change EvalsToInTime machine.step (config (.loop .restoreRow) S) (some (config .finishRow S')) _ at h
  rw [List.length_replicate] at h
  have hS' : S' = setStack (setStack S .scratch []) .rowWidth (List.replicate n true) := by
    funext stack
    cases stack <;> simp [S', setStack, deposit_flatMap_apply, jobWrites, hRow]
  rw [hS'] at h
  exact h


private def thenRun {a b c : Cfg} {m n : ℕ}
    (first : EvalsToInTime machine.step a (some b) m)
    (second : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (m + n) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ first second

private def rowsTime (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | rows + 1 => (2 * n + 4) + rowsTime (n + 1) rows

private theorem rowsTime_bound (n rows : ℕ) :
    rowsTime n rows ≤ (2 * (n + rows) + 4) * rows + 1 := by
  induction rows generalizing n with
  | zero => simp [rowsTime]
  | succ r ih =>
    have hLimit : 2 * n + 4 ≤ 2 * (n + (r + 1)) + 4 := by omega
    calc
      rowsTime n (r + 1) = (2 * n + 4) + rowsTime (n + 1) r := rfl
      _ ≤ (2 * (n + (r + 1)) + 4) + ((2 * (n + 1 + r) + 4) * r + 1) :=
        Nat.add_le_add hLimit (ih (n + 1))
      _ = _ := by
        rw [show n + 1 + r = n + (r + 1) by omega, Nat.mul_succ]
        omega

private def rowResult (S : Stacks) (n rows : ℕ) : Stacks :=
  setStack (setStack (setStack S .rows []) .rowWidth (List.replicate (n + rows) true))
    .reversedOutput (false :: (rowsCode n rows).reverse ++ S .reversedOutput)

private def rowExecution (S : Stacks) (n rows : ℕ)
    (hWidth : S .rowWidth = List.replicate n true)
    (hRows : S .rows = List.replicate rows true) (hScratch : S .scratch = []) :
    EvalsToInTime machine.step (config .startRow S)
      (some (config (.loop .reverseCircuit) (rowResult S n rows))) (rowsTime n rows) := by
  induction rows generalizing S n with
  | zero =>
    change EvalsToInTime machine.step _ _ 1
    apply oneStep
    rw [step_startRow_empty S hRows]
    have hResult : rowResult S n 0 =
        setStack S .reversedOutput (false :: S .reversedOutput) := by
      funext stack
      cases stack <;> simp [rowResult, setStack, rowsCode, hWidth, hRows]
    rw [hResult]
  | succ rows ih =>
    let S₁ := setStack S .rows (List.replicate rows true)
    have hStart : machine.step (config .startRow S) = some (config (.loop .emitRow) S₁) :=
      step_startRow_cons S (List.replicate rows true) (by
        simpa only [List.replicate_succ] using hRows)
    have hEmit := emitRowExecution S₁ n (by simpa [S₁, setStack] using hWidth)
      (by simpa [S₁, setStack] using hScratch)
    let S₂ := setStack (setStack (setStack S₁ .rowWidth []) .scratch (List.replicate n true))
      .reversedOutput (List.replicate (4 * n) true ++ S₁ .reversedOutput)
    have hRestore := restoreRowExecution S₂ n (by simp [S₂, setStack]) (by simp [S₂, setStack])
    let S₃ := setStack (setStack S₂ .scratch []) .rowWidth (List.replicate n true)
    let S₄ := setStack (setStack S₃ .rowWidth (true :: S₃ .rowWidth)) .reversedOutput
      (false :: true :: S₃ .reversedOutput)
    have hFinish := oneStep (step_finishRow S₃)
    have hRest := ih S₄ (n + 1) (by simp [S₄, S₃, setStack, List.replicate_succ])
      (by simp [S₄, S₃, S₂, S₁, setStack]) (by simp [S₄, S₃, setStack])
    have hBoth := thenRun (thenRun (thenRun (thenRun (oneStep hStart) hEmit) hRestore) hFinish) hRest
    have hResult : rowResult S₄ (n + 1) rows = rowResult S n (rows + 1) := by
      funext stack
      cases stack <;>
        (simp [rowResult, S₄, S₃, S₂, S₁, setStack, rowsCode, rowCode, hScratch,
          Nat.add_assoc, Nat.add_left_comm, List.reverse_append, List.append_assoc]; try omega)
    have hTime : 1 + (n + 1) + (n + 1) + 1 + rowsTime (n + 1) rows = rowsTime n (rows + 1) := by
      rw [rowsTime]
      omega
    rw [hResult, hTime] at hBoth
    exact hBoth


private def clearExecution (job : Job) (next : Label)
    (hWrites : jobWrites job = fun _ => [])
    (hDone : jobDone job = jump next)
    (S : Stacks) :
    EvalsToInTime machine.step (config (.loop job) S)
      (some (config next (setStack S (jobSource job) []))) ((S (jobSource job)).length + 1) := by
  have h := loopExecution job (S (jobSource job)) S rfl
  have hFinish : (show Cfg from stepAux (jobDone job) none
      (deposit ((S (jobSource job)).flatMap (jobWrites job)) (setStack S (jobSource job) []))) =
      config next (setStack S (jobSource job) []) := by
    rw [hDone, hWrites, List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
    rfl
  change EvalsToInTime machine.step _ (some (show Cfg from stepAux (jobDone job) none
    (deposit ((S (jobSource job)).flatMap (jobWrites job)) (setStack S (jobSource job) [])))) _ at h
  rw [hFinish] at h
  exact h

private def moveExecution (job : Job) (target : Stack) (next : Label)
    (hWrites : jobWrites job = fun b => [(target, b)])
    (hDone : jobDone job = jump next)
    (hSource : jobSource job ≠ target)
    (S : Stacks) :
    EvalsToInTime machine.step (config (.loop job) S)
      (some (config next (setStack (setStack S (jobSource job) []) target
        ((S (jobSource job)).reverse ++ S target)))) ((S (jobSource job)).length + 1) := by
  have h := loopExecution job (S (jobSource job)) S rfl
  let S' := deposit ((S (jobSource job)).flatMap (jobWrites job)) (setStack S (jobSource job) [])
  have hS : S' = setStack (setStack S (jobSource job) []) target
      ((S (jobSource job)).reverse ++ S target) := by
    funext stack
    by_cases hTarget : stack = target
    · subst stack
      simp [S', setStack, deposit_flatMap_apply, hWrites, Ne.symm hSource]
    · simp [S', setStack, deposit_flatMap_apply, hWrites, hTarget, Ne.symm hTarget]
  have hFinish : (show Cfg from stepAux (jobDone job) none S') = config next S' := by
    rw [hDone]
    rfl
  change EvalsToInTime machine.step _ (some (show Cfg from stepAux (jobDone job) none S')) _ at h
  rw [hFinish, hS] at h
  exact h

private theorem unaryField_reverse (n : ℕ) :
    (selfDelim (unary n)).reverse = false :: List.replicate (2 * n) true := by
  change (padEnc (unary n) ++ [false]).reverse = _
  simp [padEnc_unary]

private def emitUnaryExecution (job : Job) (next : Label)
    (hWrites : jobWrites job = fun _ => List.replicate 2 (.reversedOutput, true))
    (hDone : jobDone job = write [(.reversedOutput, false)] (jump next))
    (hSource : jobSource job ≠ .reversedOutput)
    (S : Stacks) :
    EvalsToInTime machine.step (config (.loop job) S)
      (some (config next (setStack (setStack S (jobSource job) []) .reversedOutput
        ((selfDelim (unary (S (jobSource job)).length)).reverse ++ S .reversedOutput))))
      ((S (jobSource job)).length + 1) := by
  have h := loopExecution job (S (jobSource job)) S rfl
  let S' := deposit ((S (jobSource job)).flatMap (jobWrites job)) (setStack S (jobSource job) [])
  have hS : S' = setStack (setStack S (jobSource job) []) .reversedOutput
      (List.replicate (2 * (S (jobSource job)).length) true ++ S .reversedOutput) := by
    funext stack
    by_cases hTarget : stack = Stack.reversedOutput
    · subst stack
      simp [S', setStack, deposit_flatMap_apply, hWrites, Ne.symm hSource]
      change ((S (jobSource job)).flatMap fun _ => List.replicate 2 true).reverse = _
      rw [flatMap_repeat, List.reverse_replicate]
    · simp [S', setStack, deposit_flatMap_apply, hWrites, hTarget, Ne.symm hTarget]
  have hFinish : (show Cfg from stepAux (jobDone job) none S') =
      config next (setStack S' .reversedOutput (false :: S' .reversedOutput)) := by
    rw [hDone]
    rfl
  change EvalsToInTime machine.step _ (some (show Cfg from stepAux (jobDone job) none S')) _ at h
  rw [hFinish, hS] at h
  simpa only [setStack, Function.update_self, Function.update_idem, unaryField_reverse,
    List.cons_append] using h

private theorem selfDelim_length (bytes : Str) : (selfDelim bytes).length = 2 * bytes.length + 1 := by
  change (padEnc bytes ++ [false]).length = _
  rw [List.length_append]
  congr 1
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    simp only [padEnc, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at *
    omega

private theorem rowsCode_length (n rows : ℕ) :
    (rowsCode n rows).length ≤ (4 * (n + rows) + 2) * rows := by
  induction rows generalizing n with
  | zero => rfl
  | succ r ih =>
    have hLimit : 4 * n + 2 ≤ 4 * (n + (r + 1)) + 2 := by omega
    calc
      (rowsCode n (r + 1)).length = (4 * n + 2) + (rowsCode (n + 1) r).length := by
        simp [rowsCode, rowCode]
        omega
      _ ≤ (4 * (n + (r + 1)) + 2) + (4 * (n + 1 + r) + 2) * r :=
        Nat.add_le_add hLimit (ih (n + 1))
      _ = _ := by
        rw [show n + 1 + r = n + (r + 1) by omega, Nat.mul_succ, Nat.add_comm]


private def parse (input : Str) : Str × Str × Str × Str :=
  let (width, next) := splitField input
  let (circ, next) := splitField next
  let (wires, rest) := splitField next
  (width, circ, wires, rest)

private def parsedStacks (width circ wires rest : Str) : Stacks
  | .input => rest
  | .width => List.replicate (width.length + (wires.count false + 1)) true
  | .rowWidth | .flag => List.replicate width.length true
  | .rows => List.replicate (wires.count false + 1) true
  | .circuit => (selfDelim circ).reverse
  | .wires => (selfDelim wires).reverse
  | _ => []

private def writeWidth (_ : Bool) : List (Stack × Bool) :=
  [(.width, true), (.rowWidth, true), (.flag, true)]

private def writeCircuit (b : Bool) : List (Stack × Bool) :=
  [(.circuit, true), (.circuit, b)]

private def writeWires (b : Bool) : List (Stack × Bool) :=
  [(.wires, true), (.wires, b)] ++ if b then [] else [(.width, true), (.rows, true)]

private theorem writeWidth_filter (stack : Stack) :
    (fun b => (writeWidth b).filterMap (fun (k, bit) => if k = stack then some bit else none)) =
      fun _ => if stack = .width ∨ stack = .rowWidth ∨ stack = .flag then
        List.replicate 1 true else [] := by
  funext b
  cases stack <;> cases b <;> decide

private theorem writeCircuit_filter (stack : Stack) :
    (fun b => (writeCircuit b).filterMap (fun (k, bit) => if k = stack then some bit else none)) =
      fun b => if stack = .circuit then [true, b] else [] := by
  funext b
  cases stack <;> cases b <;> decide

private theorem writeWires_filter (stack : Stack) :
    (fun b => (writeWires b).filterMap (fun (k, bit) => if k = stack then some bit else none)) =
      fun b => if stack = .wires then [true, b] else
        if stack = .width ∨ stack = .rows then
          if b then [] else [true]
        else [] := by
  funext b
  cases stack <;> cases b <;> decide

private def initialStacks (input : Str) : Stacks
  | .input => input
  | _ => []

private theorem initList_config (input : Str) :
    initList machine input = config .scanWidth (initialStacks input) := by
  change config .scanWidth (initList machine input).stk = config .scanWidth (initialStacks input)
  congr 1
  funext stack
  cases stack <;> rfl

private theorem parse_length (input : Str) :
    (parse input).1.length + (parse input).2.1.length + (parse input).2.2.1.length +
      (parse input).2.2.2.length ≤ input.length := by
  rcases hw : splitField input with ⟨width, rest₁⟩
  rcases hc : splitField rest₁ with ⟨circ, rest₂⟩
  rcases hr : splitField rest₂ with ⟨wires, rest⟩
  have h₁ := splitField_length input
  have h₂ := splitField_length rest₁
  have h₃ := splitField_length rest₂
  rw [hw] at h₁
  rw [hc] at h₂
  rw [hr] at h₃
  change width.length + rest₁.length ≤ input.length at h₁
  change circ.length + rest₂.length ≤ rest₁.length at h₂
  change wires.length + rest.length ≤ rest₂.length at h₃
  simp only [parse, hw, hc, hr]
  omega

private theorem parse_target (C : TargetCircuit) :
    parse C.encode = (unary C.n, encCirc C.circ, wireList C.outW, []) := by
  change parse (selfDelim (unary C.n) ++ (selfDelim (encCirc C.circ) ++
    (selfDelim (wireList C.outW) ++ []))) = _
  simp only [parse, splitField_selfDelim]

private theorem count_false_wireList {n : ℕ} (wires : List (Fin n)) :
    (wireList wires).count false = wires.length := by
  induction wires with
  | nil => rfl
  | cons w wires ih =>
    change (selfDelim (unary w.val) ++ wireList wires).count false = wires.length + 1
    rw [List.count_append, ih, selfDelim, List.count_append]
    have h : false ∉ (unary w.val).flatMap (fun b => [true, b]) := by
      simp [unary]
    rw [List.count_eq_zero_of_not_mem h]
    simp [Nat.add_comm]

private theorem deposit_finishCircuit (S : Stacks) (stack : Stack) :
    deposit [(.circuit, false)] S stack =
      if stack = .circuit then false :: S stack else S stack := by
  cases stack <;> simp [deposit]

private theorem deposit_finishParsing (S : Stacks) (stack : Stack) :
    deposit [(.wires, false), (.width, true), (.rows, true)] S stack =
      if stack = .wires then false :: S stack else
        if stack = .width ∨ stack = .rows then true :: S stack else S stack := by
  cases stack <;> simp [deposit]

private theorem flatMap_singleton_true (bytes : Str) :
    (bytes.flatMap fun _ => [true]) = List.replicate bytes.length true := by
  simpa only [List.replicate_one, one_mul] using flatMap_repeat bytes 1 true

private theorem flatMap_constant_nil (bytes : Str) :
    (bytes.flatMap fun _ => ([] : Str)) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

private def parseExecution (input : Str) :
    let (width, circ, wires, rest) := parse input
    EvalsToInTime machine.step (initList machine input)
      (some (config (.loop .clearInput) (parsedStacks width circ wires rest)))
      (width.length + 1 + (circ.length + 1) + (wires.length + 1) + 1) := by
  rcases hw : splitField input with ⟨width, rest₁⟩
  rcases hc : splitField rest₁ with ⟨circ, rest₂⟩
  rcases hr : splitField rest₂ with ⟨wires, rest⟩
  simp only [parse, hw, hc, hr]
  let S₀ := initialStacks input
  let S₁ := deposit (width.flatMap writeWidth) (Function.update S₀ .input rest₁)
  let S₂ := deposit [(.circuit, false)]
    (deposit (circ.flatMap writeCircuit) (Function.update S₁ .input rest₂))
  let S₃ := deposit (wires.flatMap writeWires) (Function.update S₂ .input rest)
  have hFirst := scanExecution .scanWidth .scanCircuit writeWidth [] rfl
    (fun bit S => by simp [writeWidth, deposit]) S₀ input rfl
  have hSecond := scanExecution .scanCircuit .scanWires writeCircuit [(.circuit, false)] rfl
    (fun bit S => by simp [writeCircuit, deposit]) S₁ rest₁
    (by simp [S₁, deposit_flatMap_apply, writeWidth_filter])
  have hThird := scanExecution .scanWires .finishField writeWires [] rfl
    (fun bit S => by cases bit <;> simp [writeWires, deposit]) S₂ rest₂
    (by simp [S₂, deposit_finishCircuit, deposit_flatMap_apply, writeCircuit_filter])
  rw [hw] at hFirst
  rw [hc] at hSecond
  rw [hr] at hThird
  change EvalsToInTime machine.step (config .scanWidth S₀) (some (config .scanCircuit S₁))
    (width.length + 1) at hFirst
  change EvalsToInTime machine.step (config .scanCircuit S₁) (some (config .scanWires S₂))
    (circ.length + 1) at hSecond
  change EvalsToInTime machine.step (config .scanWires S₂) (some (config .finishField S₃))
    (wires.length + 1) at hThird
  have hFinish : machine.step (config .finishField S₃) = some
      (config (.loop .clearInput) (parsedStacks width circ wires rest)) := by
    change some (stepAux (program .finishField) none S₃) = _
    rw [program, stepAux_write, stepAux_jump]
    congr 2
    funext stack
    cases stack <;>
      simp [S₀, S₁, S₂, S₃, initialStacks, parsedStacks, deposit_finishCircuit,
        deposit_finishParsing, deposit_flatMap_apply, writeWidth_filter, writeCircuit_filter,
        writeWires_filter, flatMap_singleton_true, flatMap_constant_nil, flatMap_false, selfDelim,
        List.reverse_append, List.replicate_succ, List.replicate_append_replicate, Nat.add_left_comm]
    rw [← List.replicate_succ, Nat.add_assoc]
  have hBoth := EvalsToInTime.trans _ _ _ _ _ _ hFirst hSecond
  have hThree := EvalsToInTime.trans _ _ _ _ _ _ hBoth hThird
  have hAll := EvalsToInTime.trans _ _ _ _ _ _ hThree (oneStep hFinish)
  have hTime : 1 + ((wires.length + 1) + ((circ.length + 1) + (width.length + 1))) =
      width.length + 1 + (circ.length + 1) + (wires.length + 1) + 1 := by omega
  rw [hTime] at hAll
  rw [initList_config]
  exact hAll

private def finishStacks (n rows : ℕ) (circ wires rest : Str) : Stacks
  | .input => rest
  | .width => List.replicate (n + rows) true
  | .rowWidth | .flag => List.replicate n true
  | .rows => List.replicate rows true
  | .circuit => (selfDelim circ).reverse
  | .wires => (selfDelim wires).reverse
  | _ => []

private def moveStacks (job : Job) (target : Stack) (S : Stacks) : Stacks :=
  setStack (setStack S (jobSource job) []) target ((S (jobSource job)).reverse ++ S target)

private def unaryStacks (job : Job) (S : Stacks) : Stacks :=
  setStack (setStack S (jobSource job) []) .reversedOutput
    ((selfDelim (unary (S (jobSource job)).length)).reverse ++ S .reversedOutput)

private def outputCode (n rows : ℕ) (circ wires : Str) : Str :=
  selfDelim (unary (n + rows)) ++ (rowsCode n rows ++ [false]) ++
    selfDelim circ ++ selfDelim (unary n) ++ selfDelim wires

private theorem outputCode_eq (n rows : ℕ) (circ wires : Str) :
    outputCode n rows circ wires = tup [unary (n + rows),
      tup (List.ofFn fun j : Fin rows => unary (n + j.val)), circ, unary n, wires] := by
  simp [outputCode, rowsCode_eq, tup, selfDelim, padEnc, List.append_assoc]

private def finishTime (n rows : ℕ) (circ wires rest : Str) : ℕ :=
  rest.length + 1 + (n + rows + 1) + rowsTime n rows +
    2 * ((selfDelim circ).length + 1) + (n + 1) + 2 * ((selfDelim wires).length + 1) +
    (n + rows + 1) + ((outputCode n rows circ wires).length + 1) + 1

set_option maxHeartbeats 2000000 in
private def finishExecution (n rows : ℕ) (circ wires rest : Str) :
    EvalsToInTime machine.step (config (.loop .clearInput) (finishStacks n rows circ wires rest))
      (some (haltList machine (outputCode n rows circ wires))) (finishTime n rows circ wires rest) := by
  let S := finishStacks n rows circ wires rest
  let S₀ := setStack S .input []
  let S₁ := unaryStacks .emitWidth S₀
  let S₂ := rowResult S₁ n rows
  let S₃ := moveStacks .reverseCircuit .scratch S₂
  let S₄ := moveStacks .copyCircuit .reversedOutput S₃
  let S₅ := unaryStacks .emitFlag S₄
  let S₆ := moveStacks .reverseWires .scratch S₅
  let S₇ := moveStacks .copyWires .reversedOutput S₆
  let S₈ := setStack S₇ .rowWidth []
  let S₉ := moveStacks .reverseOutput .output S₈
  have h₀ := clearExecution .clearInput (.loop .emitWidth) rfl rfl S
  have h₁ := emitUnaryExecution .emitWidth .startRow rfl rfl (by decide) S₀
  have h₂ := rowExecution S₁ n rows
    (by simp [S₁, S₀, S, unaryStacks, setStack, jobSource, finishStacks])
    (by simp [S₁, S₀, S, unaryStacks, setStack, jobSource, finishStacks])
    (by simp [S₁, S₀, S, unaryStacks, setStack, jobSource, finishStacks])
  have h₃ := moveExecution .reverseCircuit .scratch (.loop .copyCircuit) rfl rfl (by decide) S₂
  have h₄ := moveExecution .copyCircuit .reversedOutput (.loop .emitFlag) rfl rfl (by decide) S₃
  have h₅ := emitUnaryExecution .emitFlag (.loop .reverseWires) rfl rfl (by decide) S₄
  have h₆ := moveExecution .reverseWires .scratch (.loop .copyWires) rfl rfl (by decide) S₅
  have h₇ := moveExecution .copyWires .reversedOutput (.loop .clearRowWidth) rfl rfl (by decide) S₆
  have h₈ := clearExecution .clearRowWidth (.loop .reverseOutput) rfl rfl S₇
  have h₉ := moveExecution .reverseOutput .output .halt rfl rfl (by decide) S₈
  have hOutputStack : S₈ .reversedOutput = (outputCode n rows circ wires).reverse := by
    simp [S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, S₀, S, setStack, moveStacks, unaryStacks,
      finishStacks, rowResult, jobSource, outputCode, List.reverse_append, List.append_assoc]
  have hHalt : machine.step (config .halt S₉) =
      some (haltList machine (outputCode n rows circ wires)) := by
    have hStacks : S₉ = (haltList machine (outputCode n rows circ wires)).stk := by
      funext stack
      cases stack <;> first | change _ = outputCode n rows circ wires | change _ = ([] : Str)
      all_goals
        simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, S₀, S, moveStacks,
          unaryStacks, setStack, finishStacks, rowResult, jobSource, outputCode,
          List.reverse_append, List.append_assoc]
    change (some (⟨none, none, S₉⟩ : Cfg)) = _
    rw [hStacks]
    rfl
  let h := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun (thenRun
      (thenRun (thenRun (thenRun h₀ h₁) h₂) h₃) h₄) h₅) h₆) h₇) h₈) h₉) (oneStep hHalt)
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  simp [S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, S₀, S, moveStacks,
    unaryStacks, setStack, finishStacks, rowResult, jobSource, finishTime, outputCode]
  omega


private theorem finishTime_bound (length n rows : ℕ) (circ wires rest : Str)
    (hn : n ≤ length) (hr : rows ≤ length + 1)
    (hc : circ.length ≤ length) (hw : wires.length ≤ length) (ht : rest.length ≤ length) :
    finishTime n rows circ wires rest ≤ 70 * (length + 1) ^ 2 := by
  let t := length + 1
  have ht₁ : 1 ≤ t := by omega
  have htsq : t ≤ t ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left t ht₁
  have hBoth : n + rows ≤ 2 * t := by omega
  have hRowsTime : rowsTime n rows ≤ 4 * t ^ 2 + 4 * t + 1 := by
    calc
      _ ≤ (2 * (n + rows) + 4) * rows + 1 := rowsTime_bound n rows
      _ ≤ (4 * t + 4) * t + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hr) 1
      _ = _ := by ring
  have hRowsCode : (rowsCode n rows).length ≤ 8 * t ^ 2 + 2 * t := by
    calc
      _ ≤ (4 * (n + rows) + 2) * rows := rowsCode_length n rows
      _ ≤ (8 * t + 2) * t := Nat.mul_le_mul (by omega) hr
      _ = _ := by ring
  simp only [finishTime, outputCode, List.length_append, selfDelim_length, unary,
    List.length_replicate, List.length_cons, List.length_nil]
  change _ ≤ 70 * t ^ 2
  omega


private def compile (input : Str) : Str :=
  let (width, circ, wires, _) := parse input
  outputCode width.length (wires.count false + 1) circ wires

private def compileExecution (input : Str) :
    TM2OutputsInTime machine input (some (compile input)) (80 * (input.length + 1) ^ 2) := by
  rcases hp : parse input with ⟨width, circ, wires, rest⟩
  have hParse := parseExecution input
  rw [hp] at hParse
  change EvalsToInTime machine.step (initList machine input)
    (some (config (.loop .clearInput)
      (finishStacks width.length (wires.count false + 1) circ wires rest)))
    (width.length + 1 + (circ.length + 1) + (wires.length + 1) + 1) at hParse
  have hFinish := finishExecution width.length (wires.count false + 1) circ wires rest
  have hBoth := thenRun hParse hFinish
  have hSizes := parse_length input
  rw [hp] at hSizes
  change width.length + circ.length + wires.length + rest.length ≤ input.length at hSizes
  have hCount := List.count_le_length (l := wires) (a := false)
  have hEnd := finishTime_bound input.length width.length (wires.count false + 1) circ wires rest
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSquare : input.length + 1 ≤ (input.length + 1) ^ 2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (input.length + 1) (Nat.le_add_left 1 input.length)
  have hAtLeastOne : 1 ≤ input.length + 1 := by omega
  rw [show compile input = outputCode width.length (wires.count false + 1) circ wires by
    simp only [compile, hp]]
  refine ⟨hBoth.toEvalsTo, hBoth.steps_le_m.trans ?_⟩
  omega

private noncomputable def computation : TM2ComputableInPolyTime (id : Str → Str) id compile where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 80 * (Polynomial.X + 1) ^ 2
  outputsFun input := by
    let Runs (i o : Str) (time : ℕ) := TM2OutputsInTime machine i (some o) time
    change Runs (input.map id) ((compile input).map id)
      ((Polynomial.C 80 * (Polynomial.X + 1) ^ 2).eval input.length)
    rw [List.map_id, List.map_id, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact compileExecution input

private theorem compile_target (C : TargetCircuit) :
    compile C.encode = tup [unary (C.n + (C.outW.length + 1)),
      tup (List.ofFn fun j : Fin (C.outW.length + 1) => unary (C.n + j.val)),
      encCirc C.circ, unary C.n, wireList C.outW] := by
  simp only [compile, parse_target, unary, List.length_replicate, count_false_wireList,
    outputCode_eq]

end ResamplerCompiler
end QSampVerif

open QSampVerif QAlgorithms.Complexity

theorem solution :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ C : TargetCircuit, C.Valid →
        f C.encode = tup [unary (C.n + (C.outW.length + 1)),
          tup (List.ofFn fun j : Fin (C.outW.length + 1) => unary (C.n + j.val)),
          encCirc C.circ, unary C.n, wireList C.outW] :=
  ⟨ResamplerCompiler.compile, ⟨ResamplerCompiler.computation⟩,
    fun C _ => ResamplerCompiler.compile_target C⟩
