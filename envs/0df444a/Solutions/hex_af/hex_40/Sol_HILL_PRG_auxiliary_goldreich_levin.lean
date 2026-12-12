-- Prove2me | solution 1 for HILL.PRG.auxiliary_goldreich_levin
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:32:00.067069+00:00
-- url     : https://prove2.me/submissions/1c2db4a0-b289-494d-ad21-04121d9c4831

import Theorems.hex_f5.hex_51.Thm_HILL_PRG_batch_calls_polytime
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_49.hex_f4.Def_PricingWithTips3DM_0b2f8d1d07e5b5a6b6ac84b8
import Definitions.hex_81.hex_a1.Def_PricingWithTips3DM_693ce23dec6dc45ed34c4fb1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Induction
import Mathlib.Data.List.TakeDrop
import Definitions.hex_46.hex_07.Def_PricingWithTips3DM_d8886977e67d59ff4f35de9d
import Definitions.hex_91.hex_23.Def_PricingWithTips3DM_3799fd79c9b0b4d68c438353
import Definitions.hex_23.hex_d5.Def_PricingWithTips3DM_4901b5edb9039a7b71dab674
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-
TM2 word codecs, composition helpers, arithmetic and formatter adapted from
kmehltretter82, Prove2Me submission 60ed1103-ce11-4840-9993-39c0c8f7a32d
for HILL.PRG.false_entropy_to_pseudoentropy_with_gap (Apache-2.0).
The indexed mapper below modifies the affine-row formatter to emit successively
longer unary row indices together with the same arbitrary binary input.
-/
namespace HILL.PRG.MachineContracts

/-- Escape data bits so a zero at a token boundary terminates a word. -/
def quoteBits (w : Bits) : Bits :=
  w.flatMap (fun b => [true, b])

/-- Every word, including an empty word, pays for one delimiter. -/
def encodeWords (ws : List Bits) : Bits :=
  ws.flatMap (fun w => quoteBits w ++ [false])

/-- A new word-level subroutine compiler; not a finite-alphabet symbol map. -/
def BatchCallsContract : Prop :=
  ∀ (M : Bits → Bits), PolyTimeComputable M →
    ∃ B : Bits → Bits, PolyTimeComputable B ∧
      ∀ (n a : ℕ) (xs : List Bits),
        B (encAdvice n a (encodeWords xs)) =
          encodeWords (xs.map (fun x => M (encAdvice n a x)))

end HILL.PRG.MachineContracts
section HILL416_WordCodecs

namespace HILL.PRG.WordCodecs

open MachineContracts CLRS.Chapter34.Turing.PolyBuilder

private def unquoteSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := false
  action dataBit bit := if dataBit then ([bit], false) else ([], bit)
  finish _ := []

/-- Drop word separators and undo the bit escaping in a framed stream. -/
def unquoteWords : Bits → Bits := rewriteStatefulFlatMap unquoteSpec

theorem unquoteWords_polytime : PolyTimeComputable unquoteWords :=
  ⟨statefulFlatMap_computableInPolyTime unquoteSpec⟩

private theorem unquote_quote (w suffix : Bits) :
    rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits w ++ suffix) =
      w ++ rewriteStatefulFlatMapFrom unquoteSpec false suffix := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change b :: rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits rest ++ suffix) = _
    rw [ih]
    rfl

theorem unquoteWords_encodeWords (w : List Bits) :
    unquoteWords (encodeWords w) = w.flatten := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [show encodeWords (x :: xs) = quoteBits x ++ false :: encodeWords xs by
      simp [encodeWords, List.append_assoc]]
    change rewriteStatefulFlatMapFrom unquoteSpec false
      (quoteBits x ++ false :: encodeWords xs) = x ++ xs.flatten
    rw [unquote_quote]
    exact congrArg (x ++ ·) ih

private def parameterSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := true
  action active bit := if active && bit then ([true], true) else ([], false)
  finish _ := []

/-- Read the first unary field. -/
def unaryParameter : Bits → Bits := rewriteStatefulFlatMap parameterSpec

theorem unaryParameter_polytime : PolyTimeComputable unaryParameter :=
  ⟨statefulFlatMap_computableInPolyTime parameterSpec⟩

private theorem parameterSpec_inactive (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec false w = [] := by
  induction w with
  | nil => rfl
  | cons b rest ih => exact ih

private theorem parameterSpec_replicate (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec true (List.replicate n true ++ w) =
      List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec true w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (true :: ·) ih

theorem unaryParameter_replicate (n : ℕ) (w : Bits) :
    unaryParameter (List.replicate n true ++ false :: w) = List.replicate n true := by
  unfold unaryParameter rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom parameterSpec true
    (List.replicate n true ++ false :: _) = _
  rw [parameterSpec_replicate]
  change List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec false _ = _
  simp [parameterSpec_inactive]

theorem unaryParameter_encAdvice (n a : ℕ) (w : Bits) :
    unaryParameter (encAdvice n a w) = List.replicate n true :=
  unaryParameter_replicate n (List.replicate a true ++ false :: w)

private def headerSpec (preserve : Bool) : StatefulFlatMapSpec (Fin 3) Bool Bool where
  initial := 0
  action mode bit :=
    if mode = 2 then (if preserve then [] else [bit], mode)
    else (if preserve then [bit] else [], if bit then mode else mode + 1)
  finish _ := []

/-- Keep one side of the split after the second unary field. -/
def splitAdviceHeader (preserve : Bool) : Bits → Bits :=
  rewriteStatefulFlatMap (headerSpec preserve)

theorem splitAdviceHeader_polytime (preserve : Bool) :
    PolyTimeComputable (splitAdviceHeader preserve) :=
  ⟨statefulFlatMap_computableInPolyTime (headerSpec preserve)⟩

private theorem headerSpec_replicate (preserve : Bool) (mode : Fin 3) (hn : mode ≠ 2)
    (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) mode (List.replicate n true ++ w) =
      (if preserve then List.replicate n true else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) mode w := by
  induction n with
  | zero => cases preserve <;> rfl
  | succ n ih =>
    cases preserve <;>
      simp [List.replicate_succ, rewriteStatefulFlatMapFrom, headerSpec, hn] at ih ⊢ <;>
      rw [ih]

private theorem headerSpec_payload (preserve : Bool) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w = if preserve then [] else w := by
  induction w with
  | nil => cases preserve <;> rfl
  | cons b rest ih =>
    cases preserve <;>
      simp [rewriteStatefulFlatMapFrom, headerSpec] at ih ⊢ <;>
      rw [ih]

theorem splitAdviceHeader_encAdvice (preserve : Bool) (n a : ℕ) (w : Bits) :
    splitAdviceHeader preserve (encAdvice n a w) = if preserve then encAdvice n a [] else w := by
  unfold splitAdviceHeader rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom (headerSpec preserve) 0
    (List.replicate n true ++ false :: (List.replicate a true ++ false :: w)) = _
  rw [headerSpec_replicate preserve 0 (by decide)]
  have hOne :
      rewriteStatefulFlatMapFrom (headerSpec preserve) 0
        (false :: (List.replicate a true ++ false :: w)) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (List.replicate a true ++ false :: w) := by
    cases preserve <;> rfl
  have hTwo : rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (false :: w) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w := by
    cases preserve <;> rfl
  rw [hOne, headerSpec_replicate preserve 1 (by decide), hTwo, headerSpec_payload]
  cases preserve <;> simp [encAdvice, enc]

/-- Serial calls with the encoded inputs and unframed concatenated outputs. -/
theorem plainBatchCalls_of_batchCalls (hBatch : BatchCallsContract)
    (M : Bits → Bits) (hM : PolyTimeComputable M) :
    ∃ Q : Bits → Bits, PolyTimeComputable Q ∧
      ∀ n a (xs : List Bits),
        Q (encAdvice n a (encodeWords xs)) =
          (xs.map fun x => M (encAdvice n a x)).flatten := by
  obtain ⟨B, ⟨hB⟩, hEq⟩ := hBatch M hM
  obtain ⟨hU⟩ := unquoteWords_polytime
  refine ⟨unquoteWords ∘ B, Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch hB hU, ?_⟩
  intro n a ws
  rw [Function.comp_apply, hEq n a ws, unquoteWords_encodeWords]

end HILL.PRG.WordCodecs

end HILL416_WordCodecs

section HILL416_RepeatInput

namespace HILL.PRG

open CLRS.Chapter34.Turing.PolyBuilder WordCodecs
open Turing.TM2Comp

private def bitToFrame (b : Bool) : UnaryFrameSym := if b then .tick else .separator
private def frameToBit (s : UnaryFrameSym) : Bool := s == .tick

private theorem frameToBit_bitToFrame (b : Bool) : frameToBit (bitToFrame b) = b := by
  cases b <;> rfl

private def symbolMap {A B : Type} (f : A → B) : LoopBody A B :=
  ⟨fun x => [f x], fun _ => 1, fun _ => by simp⟩

private theorem symbolMap_apply {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (symbolMap f).emit = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x :: ·) ih

/-- Concatenate two complete outputs by running both evaluators on the same input. -/
theorem polytime_append {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let encoder := boundedLoop_computableInPolyTime (symbolMap bitToFrame)
  let decoder := boundedLoop_computableInPolyTime (symbolMap frameToBit)
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F encoder)
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G encoder)
  let pair := unaryFrameSameInputConcat_computableInPolyTime left right
  have full := TM2ComputableInPolyTime.comp_scratch pair decoder
  have hRound (w : Bits) : (w.map bitToFrame).map frameToBit = w := by
    simp [List.map_map, Function.comp_def, frameToBit_bitToFrame]
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, symbolMap_apply, List.map_append, hRound]
    using full

theorem polytime_comp {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (g ∘ f) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact TM2ComputableInPolyTime.comp_scratch F G

end HILL.PRG
end HILL416_RepeatInput
section HILL416_BlockFormatter

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.BlockFormatter

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | widthA | widthB | count | outRev | output
  deriving DecidableEq, Fintype

inductive HeaderField
  | width | count | parameter | advice
  deriving DecidableEq, Fintype

inductive Label
  | read (field : HeaderField)
  | next (side : Bool)
  | block (side : Bool)
  | clearInput | clearA | clearB | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (label : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => label))

private def write (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def has (t : Tape) (empty item : Stmt) : Stmt := pop t empty (fun _ => item)

private def active (side : Bool) : Tape := if side then .widthB else .widthA

private def afterHeader : HeaderField → Label
  | .width => .read .count
  | .count => .read .parameter
  | .parameter => .read .advice
  | .advice => .next false

private def readTrue : HeaderField → Stmt
  | .width => write .widthA true (jump (.read .width))
  | .count => write .count true (jump (.read .count))
  | .parameter => write .outRev true (jump (.read .parameter))
  | .advice => write .outRev true (jump (.read .advice))

private def readEnd (field : HeaderField) : Stmt :=
  match field with
  | .width | .count => jump (afterHeader field)
  | .parameter | .advice => write .outRev false (jump (afterHeader field))

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  write .outRev true (write .outRev b next)

private def program : Label → Stmt
  | .read field => pop .input (readEnd field) (fun b => if b then readTrue field else readEnd field)
  | .next s => has .count (jump .clearInput) (jump (.block s))
  | .block s =>
    has (active s) (write .outRev false (jump (.next !s)))
      (write (active !s) true
        (pop .input (emitBit false (jump (.block s))) (fun b => emitBit b (jump (.block s)))))
  | .clearInput => has .input (jump .clearA) (jump .clearInput)
  | .clearA => has .widthA (jump .clearB) (jump .clearA)
  | .clearB => has .widthB (jump .reverseOutput) (jump .clearB)
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => write .output b (jump .reverseOutput))

private abbrev step := TM2.step program

private def stk (input a b count rev out : Bits) : Tape → Bits
  | .input => input
  | .widthA => a
  | .widthB => b
  | .count => count
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input a b count rev out : Bits) : Cfg :=
  ⟨some l, none, stk input a b count rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def bankCfg (l : Label) (side : Bool) (input live spare count rev : Bits) : Cfg :=
  if side then cfg l input spare live count rev [] else cfg l input live spare count rev []

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .read .width
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem read_width (xs a b count rev out : Bits) :
    step (cfg (.read .width) (true :: xs) a b count rev out) =
      some (cfg (.read .width) xs (true :: a) b count rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem read_count (xs a b count rev out : Bits) :
    step (cfg (.read .count) (true :: xs) a b count rev out) =
      some (cfg (.read .count) xs a b (true :: count) rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copy_header (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    step (cfg (.read field) (true :: xs) a b count rev out) =
      some (cfg (.read field) xs a b count (true :: rev) out) := by
  rcases hf with rfl | rfl <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_header (field : HeaderField) (xs a b count rev out : Bits) :
    step (cfg (.read field) (false :: xs) a b count rev out) =
      some (cfg (afterHeader field) xs a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_missing_header (field : HeaderField) (a b count rev out : Bits) :
    step (cfg (.read field) [] a b count rev out) =
      some (cfg (afterHeader field) [] a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem start_block (side : Bool) (input activeWidth inactiveWidth count rev : Bits) :
    step (bankCfg (.next side) side input activeWidth inactiveWidth (true :: count) rev) =
      some (bankCfg (.block side) side input activeWidth inactiveWidth count rev) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emit_block_bit (side : Bool) (input live spare count rev : Bits) :
    step (bankCfg (.block side) side input (true :: live) spare count rev) =
      some (bankCfg (.block side) side input.tail live (true :: spare) count (input.headD false :: true :: rev)) := by
  cases side <;> cases input with
  | nil => (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem end_block (side : Bool) (input spare count rev : Bits) :
    step (bankCfg (.block side) side input [] spare count rev) =
      some (bankCfg (.next !side) (!side) input spare [] count (false :: rev)) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def unary : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => let q := unary xs; (q.1 + 1, q.2)

private theorem unary_size (x : Bits) : (unary x).1 + (unary x).2.length ≤ x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [unary]
    omega

private theorem unary_field (t : ℕ) (x : Bits) :
    unary (List.replicate t true ++ false :: x) = (t, x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, unary, ih]

private theorem move_true (n : ℕ) (tail : Bits) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private def readWidthRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .width) xs a b count rev out)
      (cfg (.read .count) q.2 (List.replicate q.1 true ++ a) b count rev out) (q.1+1) := by
  induction xs generalizing a with
  | nil => exact one (finish_missing_header .width a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .width xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_width xs a b count rev out)) (ih (true :: a))

private def readCountRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .count) xs a b count rev out)
      (cfg (.read .parameter) q.2 a b (List.replicate q.1 true ++ count) rev out) (q.1+1) := by
  induction xs generalizing count with
  | nil => exact one (finish_missing_header .count a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .count xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_count xs a b count rev out)) (ih (true :: count))

private def copyHeaderRun (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read field) xs a b count rev out)
      (cfg (afterHeader field) q.2 a b count (false :: (List.replicate q.1 true ++ rev)) out) (q.1+1) := by
  induction xs generalizing rev with
  | nil => simpa [unary, hf] using one (finish_missing_header field a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => simpa [unary, hf] using one (finish_header field xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (copy_header field hf xs a b count rev out)) (ih (true :: rev))

/-- Take exactly `width` bits, supplying zeroes when a malformed input ends early. -/
private def readBlock : ℕ → Bits → Bits × Bits
  | 0, xs => ([], xs)
  | n + 1, xs =>
    let remaining := readBlock n xs.tail
    (xs.headD false :: remaining.1, remaining.2)

private theorem readBlock_length (n : ℕ) (xs : Bits) : (readBlock n xs).1.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [readBlock, ih]

private theorem readBlock_rest_length (n : ℕ) (xs : Bits) : (readBlock n xs).2.length ≤ xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    exact (ih xs.tail).trans (by cases xs <;> simp)

private theorem readBlock_append (xs tail : Bits) :
    readBlock xs.length (xs ++ tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [readBlock, ih]

private def blockRun (side : Bool) (n : ℕ) (xs spare count rev : Bits) :
    let q := readBlock n xs
    Run (bankCfg (.block side) side xs (List.replicate n true) spare count rev)
      (bankCfg (.next !side) (!side) q.2 (List.replicate n true ++ spare) [] count
        (false :: (quoteBits q.1).reverse ++ rev)) (n+1) := by
  induction n generalizing xs spare rev with
  | zero => exact one (end_block side xs spare count rev)
  | succ n ih =>
    simpa [readBlock, quoteBits, List.flatMap_cons, List.reverse_append, List.replicate_succ,
      move_true, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one (emit_block_bit side xs (List.replicate n true) spare count rev))
        (ih xs.tail (true :: spare) (xs.headD false :: true :: rev))

private def drainInput (xs a b acc : Bits) :
    Run (cfg .clearInput xs a b [] acc []) (cfg .clearA [] a b [] acc []) (xs.length+1) := by
  induction xs with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearInput (bit::xs) a b [] acc []) =
        some (cfg .clearInput xs a b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainA (a b acc : Bits) :
    Run (cfg .clearA [] a b [] acc []) (cfg .clearB [] [] b [] acc []) (a.length+1) := by
  induction a with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearA [] (bit::xs) b [] acc []) =
        some (cfg .clearA [] xs b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainB (b acc : Bits) :
    Run (cfg .clearB [] [] b [] acc []) (cfg .reverseOutput [] [] [] [] acc []) (b.length+1) := by
  induction b with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearB [] [] (bit::xs) [] acc []) =
        some (cfg .clearB [] [] xs [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def finalize (acc out : Bits) :
    Run (cfg .reverseOutput [] [] [] [] acc out) (done (acc.reverse ++ out)) (acc.length+1) := by
  induction acc generalizing out with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .reverseOutput [] [] [] [] (bit::xs) out) =
        some (cfg .reverseOutput [] [] [] [] xs (bit::out)) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (bit::out))

private def noMoreBlocks (side : Bool) (n : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate n true) [] [] acc)
      (done acc.reverse) (xs.length + n + acc.length + 5) := by
  cases side with
  | false =>
    let w := List.replicate n true
    have h : step (cfg (.next false) xs w [] [] acc []) =
        some (cfg .clearInput xs w [] [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs w [] acc)) (drainA w [] acc))
        (drainB [] acc)) (finalize acc [])
  | true =>
    let w := List.replicate n true
    have h : step (cfg (.next true) xs [] w [] acc []) =
        some (cfg .clearInput xs [] w [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs [] w acc)) (drainA [] w acc))
        (drainB w acc)) (finalize acc [])

private def blocks (width : ℕ) : ℕ → Bits → List Bits
  | 0, _ => []
  | count + 1, xs =>
    let q := readBlock width xs
    q.1 :: blocks width count q.2

private theorem blocks_flatten (width : ℕ) (ws : List Bits)
    (h : ∀ x ∈ ws, x.length = width) :
    blocks width ws.length ws.flatten = ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hRead := readBlock_append x xs.flatten
    rw [hx] at hRead
    simp [blocks, hRead, ht]

private theorem quote_length (w : Bits) : (quoteBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp [quoteBits, Nat.mul_succ, Nat.add_comm]
    omega

private def blocksRun (side : Bool) (width count : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate width true) []
        (List.replicate count true) acc)
      (done (acc.reverse ++ encodeWords (blocks width count xs)))
      (count * (3*width+3) + xs.length + width + acc.length + 5) := by
  induction count generalizing side xs acc with
  | zero => simpa [blocks, encodeWords] using noMoreBlocks side width xs acc
  | succ count ih =>
    let q := readBlock width xs
    let acc' := false :: (quoteBits q.1).reverse ++ acc
    let counter := List.replicate count true
    have first := one (start_block side xs (List.replicate width true) [] counter acc)
    have middle : Run (bankCfg (.block side) side xs (List.replicate width true) [] counter acc)
        (bankCfg (.next !side) (!side) q.2 (List.replicate width true) [] counter acc') (width+1) := by
      simpa only [List.append_nil] using blockRun side width xs [] counter acc
    have hSize : acc'.length = acc.length + 2*width + 1 := by
      simp [acc', q, quote_length, readBlock_length, Nat.add_comm]
    have hOut : acc'.reverse = acc.reverse ++ quoteBits q.1 ++ [false] := by
      simp [acc', List.reverse_cons, List.reverse_append]
    have hRest : q.2.length ≤ xs.length := readBlock_rest_length width xs
    have hb :
        (1 + (width + 1)) + (count * (3*width+3) + q.2.length + width + acc'.length + 5) ≤
          (count+1) * (3*width+3) + xs.length + width + acc.length + 5 := by
      rw [Nat.add_mul, Nat.one_mul, hSize]
      omega
    simpa [blocks, encodeWords, counter, q, hOut, List.append_assoc, List.replicate_succ] using
      relax (seq (seq first middle) (ih (!side) q.2 acc')) hb


/-- Frame a fixed number of fixed-width seed words. The first two unary fields
give the width and count, and the next two are passed to the batch evaluator. -/
def format : Bits → Bits := fun w =>
  let t := unary w
  let k := unary t.2
  let n := unary k.2
  let a := unary n.2
  encAdvice n.1 a.1 (encodeWords (blocks t.1 k.1 a.2))

private def time : Polynomial ℕ :=
  ((Polynomial.X : Polynomial ℕ) + 1) * (Polynomial.C 3 * Polynomial.X + Polynomial.C 12)

set_option maxHeartbeats 1500000 in
private def formatRun (w : Bits) :
    Run (cfg (.read .width) w [] [] [] [] []) (done (format w)) (time.eval w.length) := by
  let T := unary w
  let K := unary T.2
  let N := unary K.2
  let A := unary N.2
  let revN := false :: List.replicate N.1 true
  let revA := false :: (List.replicate A.1 true ++ revN)
  have r₁ : Run (cfg (.read .width) w [] [] [] [] [])
      (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] []) (T.1+1) := by
    simpa only [List.append_nil] using readWidthRun w [] [] [] [] []
  have r₂ : Run (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] [])
      (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (K.1+1) := by
    simpa only [List.append_nil] using readCountRun T.2 (List.replicate T.1 true) [] [] [] []
  have r₃ : Run (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (N.1+1) := by
    simpa only [afterHeader, N, revN, List.append_nil] using copyHeaderRun .parameter (Or.inl rfl)
      K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] []
  have r₄ : Run (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (bankCfg (.next false) false A.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revA)
      (A.1+1) :=
    copyHeaderRun .advice (Or.inr rfl) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN []
  have hAppend (out : Bits) : revA.reverse ++ out = encAdvice N.1 A.1 out := by
    simp [encAdvice, enc, revA, revN, List.reverse_cons, List.reverse_append, List.append_assoc]
  have r₅ : Run (bankCfg (.next false) false A.2 (List.replicate T.1 true) []
        (List.replicate K.1 true) revA)
      (done (format w)) (K.1*(3*T.1+3) + A.2.length + T.1 + revA.length + 5) := by
    simpa only [format, T, K, N, A, hAppend] using blocksRun false T.1 K.1 A.2 revA
  have hT : T.1 + T.2.length ≤ w.length := unary_size w
  have hK : K.1 + K.2.length ≤ T.2.length := unary_size T.2
  have hN : N.1 + N.2.length ≤ K.2.length := unary_size K.2
  have hA : A.1 + A.2.length ≤ N.2.length := unary_size N.2
  have hLen : revA.length = N.1 + A.1 + 2 := by
    simp [revA, revN, Nat.add_comm]
    omega
  have hProd : K.1*(3*T.1+3) ≤ w.length*(3*w.length+3) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine relax (seq (seq (seq (seq r₁ r₂) r₃) r₄) r₅) ?_
  simp only [time, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  calc
    _ ≤ w.length * (3*w.length+3) + 4*w.length + 11 := by omega
    _ ≤ _ := by nlinarith

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg (.read .width) w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg (.read .width) w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem format_polytime : PolyTimeComputable format := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq] using formatRun w

theorem format_encAdvice (t n a : ℕ) (ws : List Bits)
    (hLen : ∀ w ∈ ws, w.length = t) :
    format (encAdvice t ws.length (encAdvice n a ws.flatten)) =
      encAdvice n a (encodeWords ws) := by
  simp only [format, encAdvice, enc, unary_field]
  rw [blocks_flatten t ws hLen]

/-- A single-block request keeps the requested prefix and drops the surplus bits. -/
theorem format_prefix (t n a : ℕ) (w : Bits) (h : t ≤ w.length) :
    format (encAdvice t 1 (encAdvice n a w)) =
      encAdvice n a (encodeWords [w.take t]) := by
  simp only [format, encAdvice, enc, unary_field, blocks]
  have ht : (w.take t).length = t := by simp [List.length_take, Nat.min_eq_left h]
  have hRead := readBlock_append (w.take t) (w.drop t)
  rw [ht, List.take_append_drop] at hRead
  rw [hRead]

end

end HILL.PRG.BlockFormatter

end HILL416_BlockFormatter

namespace HILL.PRG

open WordCodecs CLRS.Chapter34.Turing.PolyBuilder

private def constantWordSpec (xs : Bits) : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ _ := ([], ())
  finish _ := xs

private theorem constantWord_apply (xs w : Bits) :
    rewriteStatefulFlatMap (constantWordSpec xs) w = xs := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem polytime_constWord (xs : Bits) : PolyTimeComputable (fun _ : Bits => xs) :=
  (funext (constantWord_apply xs)) ▸ ⟨statefulFlatMap_computableInPolyTime (constantWordSpec xs)⟩

theorem polytime_idWord : PolyTimeComputable (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime id⟩

/-- Remove one terminated unary field. -/
def dropUnary (w : Bits) : Bits := splitAdviceHeader false (false :: w)

theorem dropUnary_polytime : PolyTimeComputable dropUnary :=
  polytime_comp (polytime_append (polytime_constWord [false]) polytime_idWord)
    (splitAdviceHeader_polytime false)

theorem dropUnary_replicate (p : ℕ) (w : Bits) :
    dropUnary (List.replicate p true ++ false :: w) = w :=
  splitAdviceHeader_encAdvice false 0 p w

theorem dropUnary_encAdvice (n a : ℕ) (w : Bits) :
    dropUnary (encAdvice n a w) = List.replicate a true ++ false :: w :=
  dropUnary_replicate n (List.replicate a true ++ false :: w)

/-- Keep the requested number of bits of the payload, with the width in the first field. -/
def takeUnary (w : Bits) : Bits :=
  unquoteWords (splitAdviceHeader false
    (BlockFormatter.format (unaryParameter w ++ [false, true, false, false, false] ++ dropUnary w)))

theorem takeUnary_polytime : PolyTimeComputable takeUnary :=
  polytime_comp (polytime_comp (polytime_comp
    (polytime_append (polytime_append unaryParameter_polytime
      (polytime_constWord [false, true, false, false, false])) dropUnary_polytime)
    BlockFormatter.format_polytime) (splitAdviceHeader_polytime false)) unquoteWords_polytime

theorem takeUnary_replicate (j : ℕ) (w : Bits) (h : j ≤ w.length) :
    takeUnary (List.replicate j true ++ false :: w) = w.take j := by
  simp only [takeUnary, unaryParameter_replicate, dropUnary_replicate]
  rw [show List.replicate j true ++ [false, true, false, false, false] ++ w =
    encAdvice j 1 (encAdvice 0 0 w) by simp [encAdvice, enc, List.append_assoc]]
  rw [BlockFormatter.format_prefix j 0 0 w h]
  simp only [splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false,
    unquoteWords_encodeWords, List.flatten_cons, List.flatten_nil, List.append_nil]

open MachineContracts Turing.TM2Comp
private def tagBody (tag : UnaryFrameSym) : LoopBody Bool UnaryFrameSym :=
  ⟨fun _ => [tag], fun _ => 1, fun _ => by simp⟩

private def addBody : LoopBody UnaryFrameSym Bool :=
  ⟨fun _ => [true], fun _ => 1, fun _ => by decide⟩

private def mulBody : LoopBody (UnaryFrameSym × UnaryFrameSym) Bool where
  emit q := if q.1 = .tick ∧ q.2 = .separator then [true] else []
  cost _ := 1
  emit_length_le_cost q := by split <;> decide

private theorem addBody_runs (u v : ℕ) :
    ((List.replicate u .tick ++ List.replicate v .separator) :
      List UnaryFrameSym).flatMap addBody.emit = List.replicate (u+v) true := by
  simp [addBody, List.flatMap_append, List.flatMap_replicate]

private theorem mulBody_runs (u v : ℕ) :
    nestedLoopOutput mulBody (List.replicate u .tick ++ List.replicate v .separator) =
      List.replicate (u*v) true := by
  simp [nestedLoopOutput, mulBody, List.flatMap_append, List.flatMap_replicate]

private theorem tagBody_runs (tag : UnaryFrameSym) (w : Bits) :
    w.flatMap (tagBody tag).emit = List.replicate w.length tag := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (tag :: ·) ih

/-- Multiply two lengths computed from the same input, returning the result in unary. -/
theorem polytime_unary_product {f g : Bits → Bits}
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => List.replicate ((f w).length * (g w).length) true) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F
    (boundedLoop_computableInPolyTime (tagBody .tick)))
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G
    (boundedLoop_computableInPolyTime (tagBody .separator)))
  let both := unaryFrameSameInputConcat_computableInPolyTime left right
  have h := TM2ComputableInPolyTime.comp_scratch both (nestedLoop_computableInPolyTime mulBody)
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, tagBody_runs, mulBody_runs] using h

private def quoteBody : LoopBody Bool Bool where
  emit b := [true,b]
  cost _ := 2
  emit_length_le_cost _ := by simp

theorem quoteBits_polytime : PolyTimeComputable quoteBits :=
  ⟨boundedLoop_computableInPolyTime quoteBody⟩

theorem reverseWord_polytime : PolyTimeComputable (List.reverse : Bits → Bits) :=
  ⟨reverse_computableInPolyTime (Γ := Bool)⟩

end HILL.PRG
section HILL416_DropPrefix

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

namespace HILL.PRG.DropPrefix

open Turing StateTransition WordCodecs

noncomputable section

inductive Tape
  | input | width | outRev | output
  deriving DecidableEq, Fintype

inductive Label
  | readWidth | skip | copy | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def program : Label → Stmt
  | .readWidth => pop .input (jump .skip) (fun b =>
    if b then push .width true (jump .readWidth) else jump .skip)
  | .skip => pop .width (jump .copy) (fun _ => pop .input (jump .skip) (fun _ => jump .skip))
  | .copy => pop .input (jump .reverseOutput) (fun b => push .outRev b (jump .copy))
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => push .output b (jump .reverseOutput))

private def stk (input width rev out : Bits) : Tape → Bits
  | .input => input
  | .width => width
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input width rev out : Bits) : Cfg :=
  ⟨some l, none, stk input width rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .readWidth
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev step := TM2.step program
private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def fields : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => ((fields xs).1 + 1, (fields xs).2)

private theorem fields_spec (n : ℕ) (w : Bits) :
    fields (List.replicate n true ++ false :: w) = (n, w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, fields, ih]

private theorem fields_bound (w : Bits) : (fields w).1 + (fields w).2.length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [fields]
    | true => simp only [fields, List.length_cons]; omega

def run (w : Bits) : Bits := (fields w).2.drop (fields w).1

theorem run_replicate (n : ℕ) (w : Bits) :
    run (List.replicate n true ++ false :: w) = w.drop n := by
  simp only [run, fields_spec]

private theorem readTrue (xs a rev out : Bits) :
    step (cfg .readWidth (true :: xs) a rev out) = some (cfg .readWidth xs (true :: a) rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem readEnd (xs a rev out : Bits) :
    step (cfg .readWidth (false :: xs) a rev out) = some (cfg .skip xs a rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem readEmpty (a rev out : Bits) :
    step (cfg .readWidth [] a rev out) = some (cfg .skip [] a rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def readRun (w a rev out : Bits) :
    let p := fields w
    Run (cfg .readWidth w a rev out)
      (cfg .skip p.2 (List.replicate p.1 true ++ a) rev out) (p.1 + 1) := by
  induction w generalizing a with
  | nil => exact one (readEmpty a rev out)
  | cons b xs ih =>
    cases b with
    | false => exact one (readEnd xs a rev out)
    | true =>
      have hrepr (n : ℕ) : List.replicate n true ++ true :: a =
          List.replicate (n+1) true ++ a := by
        rw [List.replicate_add]
        simp [List.append_assoc]
      simpa only [fields, hrepr, Nat.add_comm 1 ((fields xs).1 + 1)] using
        seq (one (readTrue xs a rev out)) (ih (true :: a))

private theorem skipStep (w width rev out : Bits) :
    step (cfg .skip w (true :: width) rev out) = some (cfg .skip w.tail width rev out) := by
  cases w with
  | nil => (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem skipEnd (w rev out : Bits) :
    step (cfg .skip w [] rev out) = some (cfg .copy w [] rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def skipRun (w : Bits) (n : ℕ) (rev out : Bits) :
    Run (cfg .skip w (List.replicate n true) rev out)
      (cfg .copy (w.drop n) [] rev out) (n + 1) := by
  induction n generalizing w with
  | zero => exact one (skipEnd w rev out)
  | succ n ih =>
    have hd : w.drop (n + 1) = w.tail.drop n := by cases w <;> simp
    simpa only [hd, List.replicate_succ, Nat.add_comm 1 (n + 1)] using
      seq (one (skipStep w (List.replicate n true) rev out)) (ih w.tail)

private theorem copyStep (b : Bool) (xs rev out : Bits) :
    step (cfg .copy (b :: xs) [] rev out) = some (cfg .copy xs [] (b :: rev) out) := by
  cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copyEnd (rev out : Bits) :
    step (cfg .copy [] [] rev out) = some (cfg .reverseOutput [] [] rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def copyRun (w rev out : Bits) :
    Run (cfg .copy w [] rev out)
      (cfg .reverseOutput [] [] (w.reverse ++ rev) out) (w.length + 1) := by
  induction w generalizing rev with
  | nil => exact one (copyEnd rev out)
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using seq (one (copyStep b xs rev out)) (ih (b :: rev))

private theorem emitStep (b : Bool) (w out : Bits) :
    step (cfg .reverseOutput [] [] (b :: w) out) = some (cfg .reverseOutput [] [] w (b :: out)) := by
  cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emitEnd (out : Bits) :
    step (cfg .reverseOutput [] [] [] out) = some (done out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def emitRun (rev out : Bits) :
    Run (cfg .reverseOutput [] [] rev out) (done (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact one (emitEnd out)
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using seq (one (emitStep b xs out)) (ih (b :: out))

private def runTime (w : Bits) :
    Run (cfg .readWidth w [] [] []) (done (run w)) (2 * w.length + 4) := by
  let p := fields w
  let tail := p.2.drop p.1
  have hread : Run (cfg .readWidth w [] [] []) (cfg .skip p.2 (List.replicate p.1 true) [] []) (p.1 + 1) := by
    simpa only [List.append_nil] using readRun w [] [] []
  have hcopy : Run (cfg .copy tail [] [] [])
      (cfg .reverseOutput [] [] tail.reverse []) (tail.length + 1) := by
    simpa only [List.append_nil] using copyRun tail [] []
  have hemit : Run (cfg .reverseOutput [] [] tail.reverse []) (done tail) (tail.length + 1) := by
    simpa only [List.append_nil, List.reverse_reverse, List.length_reverse] using emitRun tail.reverse []
  have hb : p.1 + p.2.length ≤ w.length := fields_bound w
  have ht : tail.length ≤ p.2.length := by simp [tail]
  exact relax (seq (seq (seq hread (skipRun p.2 p.1 [] [])) hcopy) hemit) (by omega)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg .readWidth w [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .readWidth w [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem run_polytime : PolyTimeComputable run := by
  let time : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((run w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, time, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using runTime w

end

end HILL.PRG.DropPrefix

end HILL416_DropPrefix

namespace HILL.PRG.UnpairArithmetic

theorem decode_eq_unpair {t r m : ℕ}
    (hEq : t * t + r = m) (hLe : r ≤ 2 * t) :
    (if r < t then (r, t) else (t, r - t)) = Nat.unpair m := by
  let decoded : ℕ × ℕ := if r < t then (r, t) else (t, r - t)
  have hCode : Nat.pair decoded.1 decoded.2 = m := by
    dsimp [decoded]
    split_ifs with hR
    · simpa only [Nat.pair, Prod.fst, Prod.snd, if_pos hR] using hEq
    · have hSub : ¬ t < r - t := by omega
      simp only [Nat.pair, if_neg hSub]
      omega
  change decoded = Nat.unpair m
  calc
    decoded = Nat.unpair (Nat.pair decoded.1 decoded.2) := by simp
    _ = Nat.unpair m := congrArg Nat.unpair hCode

theorem decoded_sum_le {t r m : ℕ}
    (hEq : t * t + r = m) (hLe : r ≤ 2 * t) :
    let decoded := if r < t then (r, t) else (t, r - t)
    decoded.1 + decoded.2 ≤ m := by
  dsimp only
  rw [decode_eq_unpair hEq hLe]
  exact Nat.unpair_add_le m

theorem state_bounds {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    t ≤ m ∧ r ≤ 2 * m ∧ g ≤ 2 * m := by
  have ht : t ≤ t * t := by
    cases t with
    | zero => simp
    | succ t => nlinarith
  constructor
  · omega
  constructor <;> omega

theorem token_step_invariant {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + (g + 1) = 2 * t) :
    t * t + (r + 1) = m + 1 ∧ (r + 1) + g = 2 * t := by
  constructor <;> omega

theorem rollover_invariant {t r m : ℕ}
    (hEq : t * t + r = m) (hR : r = 2 * t) :
    (t + 1) * (t + 1) + 0 = m + 1 ∧ 0 + (r + 2) = 2 * (t + 1) := by
  constructor
  · nlinarith
  · omega

theorem reset_cost_le {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    r + 4 ≤ 2 * (m + 1) + 2 := by
  have hr := (state_bounds hEq hGap).2.1
  omega

/-- The budget for n remaining ticks when q tokens have already been processed.
The constant c controls a per-tick allowance of 2*q+c+1. -/
def walkBudget (c q n : ℕ) : ℕ := n * (2 * q + n + c)

theorem walkBudget_zero (c q : ℕ) : walkBudget c q 0 = 0 := by
  simp [walkBudget]

theorem walkBudget_succ (c q n : ℕ) :
    walkBudget c q (n + 1) = 2 * q + c + 1 + walkBudget c (q + 1) n := by
  simp only [walkBudget]
  ring

theorem walkBudget_three_succ (q n : ℕ) :
    walkBudget 3 q (n + 1) = (2 * (q + 1) + 2) + walkBudget 3 (q + 1) n := by
  simp only [walkBudget]
  ring

theorem walkBudget_le_square (c q n : ℕ) :
    walkBudget c q n ≤ (q + n + c) ^ 2 := by
  unfold walkBudget
  nlinarith

theorem walkBudget_from_zero (c n : ℕ) :
    walkBudget c 0 n = n * (n + c) := by
  simp [walkBudget]

end HILL.PRG.UnpairArithmetic


/-! ## Source component: HILL416_UnpairMachine.lean -/

/-!
# A concrete unary decoder for Mathlib's natural pairing

The input bits are ignored; their number is decoded.  The result consists of
two terminated unary fields.  All work counters are stacks of Boolean tokens,
and the machine has a fixed finite set of labels and control states.
-/

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.UnpairMachine

open Turing StateTransition UnpairArithmetic

noncomputable section

inductive Tape
  | input | root | remainder | gap | first | second | output
  deriving DecidableEq, Fintype

inductive Label
  | walk | reset | clearGap | compare | clearSecond | moveRemainder | moveRoot
  | emitSecond | emitFirst
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt :=
  .load (fun _ => none) (.goto (fun _ => l))

private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt :=
  .push t (fun _ => b) next

private def token (t : Tape) (next : Stmt) : Stmt := push t true next

/-- Pop one token, remembering only whether the stack was empty. -/
private def has (t : Tape) (empty item : Stmt) : Stmt :=
  .pop t (fun _ b => b) (.branch Option.isSome item empty)

private def program : Label → Stmt
  | .walk =>
    has .input (jump .clearGap)
      (has .gap (token .root (jump .reset))
        (token .remainder (jump .walk)))
  | .reset =>
    has .remainder (token .gap (token .gap (jump .walk)))
      (token .gap (jump .reset))
  | .clearGap => has .gap (jump .compare) (jump .clearGap)
  | .compare =>
    has .root (jump .clearSecond)
      (has .remainder (token .root (jump .moveRoot))
        (token .first (token .second (jump .compare))))
  | .clearSecond => has .second (jump .moveRemainder) (jump .clearSecond)
  | .moveRemainder =>
    has .remainder (push .output false (jump .emitSecond))
      (token .second (jump .moveRemainder))
  | .moveRoot =>
    has .root (push .output false (jump .emitSecond))
      (token .second (jump .moveRoot))
  | .emitSecond =>
    has .second (push .output false (jump .emitFirst))
      (token .output (jump .emitSecond))
  | .emitFirst =>
    has .first (.load (fun _ => none) .halt)
      (token .output (jump .emitFirst))

private abbrev step := TM2.step program

private def unary (n : ℕ) : Bits := List.replicate n true

private def stk (xs : Bits) (t r g a b : ℕ) (out : Bits) : Tape → Bits
  | .input => xs
  | .root => unary t
  | .remainder => unary r
  | .gap => unary g
  | .first => unary a
  | .second => unary b
  | .output => out

private def cfg (l : Label) (xs : Bits) (t r g a b : ℕ) (out : Bits) : Cfg :=
  ⟨some l, none, stk xs t r g a b out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] 0 0 0 0 0 out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .walk
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ}
    (x : Run a b m) (y : Run b c n) : Run a c (m + n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem walk_token (bit : Bool) (xs : Bits) (t r g : ℕ) :
    step (cfg .walk (bit :: xs) t r (g + 1) 0 0 []) =
      some (cfg .walk xs t (r + 1) g 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private theorem walk_rollover (bit : Bool) (xs : Bits) (t r : ℕ) :
    step (cfg .walk (bit :: xs) t r 0 0 0 []) =
      some (cfg .reset xs (t + 1) r 0 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private theorem walk_end (t r g : ℕ) :
    step (cfg .walk [] t r g 0 0 []) =
      some (cfg .clearGap [] t r g 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private def resetRun (xs : Bits) (t r g : ℕ) :
    Run (cfg .reset xs t r g 0 0 [])
      (cfg .walk xs t 0 (g + r + 2) 0 0 []) (r + 1) := by
  induction r generalizing g with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ r ih =>
    have h : step (cfg .reset xs t (r + 1) g 0 0 []) =
        some (cfg .reset xs t r (g + 1) 0 0 []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (g + 1))

private def clearGapRun (t r g a b : ℕ) (out : Bits) :
    Run (cfg .clearGap [] t r g a b out)
      (cfg .compare [] t r 0 a b out) (g + 1) := by
  induction g with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ g ih =>
    have h : step (cfg .clearGap [] t r (g + 1) a b out) =
        some (cfg .clearGap [] t r g a b out) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private theorem unary_append_token (n : ℕ) (out : Bits) :
    unary n ++ true :: out = unary (n + 1) ++ out := by
  simp [unary, List.replicate_add, List.append_assoc]

private def emitFirstRun (a : ℕ) (out : Bits) :
    Run (cfg .emitFirst [] 0 0 0 a 0 out)
      (done (unary a ++ out)) (a + 1) := by
  induction a generalizing out with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ a ih =>
    have h : step (cfg .emitFirst [] 0 0 0 (a + 1) 0 out) =
        some (cfg .emitFirst [] 0 0 0 a 0 (true :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary_append_token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (true :: out))

private def emitSecondRun (a b : ℕ) (out : Bits) :
    Run (cfg .emitSecond [] 0 0 0 a b out)
      (done (unary a ++ false :: (unary b ++ out))) (a + b + 2) := by
  induction b generalizing out with
  | zero =>
    have h : step (cfg .emitSecond [] 0 0 0 a 0 out) =
        some (cfg .emitFirst [] 0 0 0 a 0 (false :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitFirstRun a (false :: out))
  | succ b ih =>
    have h : step (cfg .emitSecond [] 0 0 0 a (b + 1) out) =
        some (cfg .emitSecond [] 0 0 0 a b (true :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary_append_token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (true :: out))

/-- The two terminated unary fields used by the HILL advice encoding. -/
def pairFields (a b : ℕ) : Bits := encAdvice a b []

/-- Decode the input length, without assuming that its bits are all `true`. -/
def decodeWord (w : Bits) : Bits :=
  pairFields (Nat.unpair w.length).1 (Nat.unpair w.length).2

private def moveRemainderRun (r a b : ℕ) :
    Run (cfg .moveRemainder [] 0 r 0 a b [])
      (done (pairFields a (b + r))) (a + b + 2 * r + 3) := by
  induction r generalizing b with
  | zero =>
    have h : step (cfg .moveRemainder [] 0 0 0 a b []) =
        some (cfg .emitSecond [] 0 0 0 a b [false]) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [pairFields, encAdvice, enc, unary,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitSecondRun a b [false])
  | succ r ih =>
    have h : step (cfg .moveRemainder [] 0 (r + 1) 0 a b []) =
        some (cfg .moveRemainder [] 0 r 0 a (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (ih (b + 1))
    have hout : b + 1 + r = b + (r + 1) := by omega
    rw [hout] at hr
    exact relax hr (by omega)

private def moveRootRun (t a b : ℕ) :
    Run (cfg .moveRoot [] t 0 0 a b [])
      (done (pairFields a (b + t))) (a + b + 2 * t + 3) := by
  induction t generalizing b with
  | zero =>
    have h : step (cfg .moveRoot [] 0 0 0 a b []) =
        some (cfg .emitSecond [] 0 0 0 a b [false]) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [pairFields, encAdvice, enc, unary,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitSecondRun a b [false])
  | succ t ih =>
    have h : step (cfg .moveRoot [] (t + 1) 0 0 a b []) =
        some (cfg .moveRoot [] t 0 0 a (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (ih (b + 1))
    have hout : b + 1 + t = b + (t + 1) := by omega
    rw [hout] at hr
    exact relax hr (by omega)

private def clearSecondRun (r a b : ℕ) :
    Run (cfg .clearSecond [] 0 r 0 a b [])
      (cfg .moveRemainder [] 0 r 0 a 0 []) (b + 1) := by
  induction b with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ b ih =>
    have h : step (cfg .clearSecond [] 0 r 0 a (b + 1) []) =
        some (cfg .clearSecond [] 0 r 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def compareFields (t r a b : ℕ) : Bits :=
  if r < t then pairFields (a + r) (b + t)
  else pairFields (a + t) (r - t)

private def compareRun (t r a b : ℕ) :
    Run (cfg .compare [] t r 0 a b [])
      (done (compareFields t r a b)) (5 * (t + r) + 2 * a + 2 * b + 10) := by
  induction t generalizing r a b with
  | zero =>
    have h : step (cfg .compare [] 0 r 0 a b []) =
        some (cfg .clearSecond [] 0 r 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (seq (clearSecondRun r a b) (moveRemainderRun r a 0))
    apply relax (by simpa [compareFields] using hr)
    omega
  | succ t ih =>
    cases r with
    | zero =>
      have h : step (cfg .compare [] (t + 1) 0 0 a b []) =
          some (cfg .moveRoot [] (t + 1) 0 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
      have hr := seq (one h) (moveRootRun (t + 1) a b)
      apply relax (by simpa [compareFields] using hr)
      omega
    | succ r =>
      have h : step (cfg .compare [] (t + 1) (r + 1) 0 a b []) =
          some (cfg .compare [] t r 0 (a + 1) (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
      have hr := seq (one h) (ih r (a + 1) (b + 1))
      apply relax (by simpa [compareFields, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hr)
      omega

private theorem compareFields_decode (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    compareFields t r 0 0 = pairFields (Nat.unpair m).1 (Nat.unpair m).2 := by
  have hp := decode_eq_unpair hEq (show r ≤ 2 * t by omega)
  by_cases hrt : r < t
  · simpa [compareFields, hrt] using
      congrArg (fun p : ℕ × ℕ => pairFields p.1 p.2) hp
  · simpa [compareFields, hrt] using
      congrArg (fun p : ℕ × ℕ => pairFields p.1 p.2) hp

private def finishRun (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    Run (cfg .walk [] t r g 0 0 [])
      (done (pairFields (Nat.unpair m).1 (Nat.unpair m).2)) (20 * m + 32) := by
  have hr := seq (one (walk_end t r g))
    (seq (clearGapRun t r g 0 0 []) (compareRun t r 0 0))
  rw [compareFields_decode m t r g hEq hGap] at hr
  apply relax hr
  obtain ⟨ht, hr, hg⟩ := state_bounds hEq hGap
  omega

/-- The work stacks satisfy `t*t+r=m` and `r+g=2*t` after `m` input bits.
The proof consumes the remaining input and then proves the exact output. -/
private def decodeRun (xs : Bits) (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    Run (cfg .walk xs t r g 0 0 [])
      (done (pairFields (Nat.unpair (m + xs.length)).1
        (Nat.unpair (m + xs.length)).2))
      ((xs.length + 1) * (20 * (m + xs.length) + 32)) := by
  induction xs generalizing m t r g with
  | nil => simpa using finishRun m t r g hEq hGap
  | cons bit xs ih =>
    obtain ⟨ht, hr, hg⟩ := state_bounds hEq hGap
    have hlen : m + 1 + xs.length = m + (bit :: xs).length := by
      simp [Nat.add_comm, Nat.add_left_comm]
    cases g with
    | zero =>
      obtain ⟨heq', hgap'⟩ := rollover_invariant hEq (show r = 2 * t by omega)
      have hreset := resetRun xs (t + 1) r 0
      simp only [Nat.zero_add] at hreset
      have hrun := seq (one (walk_rollover bit xs t r))
        (seq hreset (ih (m + 1) (t + 1) 0 (r + 2) heq' hgap'))
      rw [hlen] at hrun
      apply relax hrun
      simp only [List.length_cons]
      nlinarith
    | succ g =>
      obtain ⟨heq', hgap'⟩ := token_step_invariant hEq hGap
      have hrun := seq (one (walk_token bit xs t r g))
        (ih (m + 1) t (r + 1) g heq' hgap')
      rw [hlen] at hrun
      apply relax hrun
      simp only [List.length_cons]
      nlinarith

private def time : Polynomial ℕ :=
  (Polynomial.X + 1) * (Polynomial.C 20 * Polynomial.X + Polynomial.C 32)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) :
    initList machine w = cfg .walk w 0 0 0 0 0 [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .walk w 0 0 0 0 0 []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk, unary]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk, unary]

/-- An explicit finite TM2 machine, with bound `(n+1)*(20*n+32)`,
computes the two unary fields of `Nat.unpair` of the input length. -/
theorem decodeWord_polytime : PolyTimeComputable decodeWord := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((decodeWord w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, decodeWord, time, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Nat.zero_add] using decodeRun w 0 0 0 0 (by omega) (by omega)

@[simp] theorem decodeWord_eq (w : Bits) :
    decodeWord w = encAdvice (Nat.unpair w.length).1 (Nat.unpair w.length).2 [] := rfl

theorem decodeWord_of_length_pair (w : Bits) (a b : ℕ)
    (h : w.length = Nat.pair a b) :
    decodeWord w = encAdvice a b [] := by
  simp [decodeWord, pairFields, h]

end

end HILL.PRG.UnpairMachine
namespace HILL.PRG
theorem isPoly_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : IsPoly g) : IsPoly f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun n => (h n).trans (hc n)⟩

/-- A fixed pair of bounded integers still fits in polynomially many unary symbols. -/
theorem isPoly_pair {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => Nat.pair (p n) (q n)) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  let d := max u v
  let a := (2*d+1)^2
  let e := max (max (2*d) a) (Nat.pair (p 0) (q 0))
  refine ⟨e, ?_⟩
  intro n
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_right _ _).trans (Nat.le_add_left _ _)
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hUD : u ≤ d := le_max_left _ _
  have hVD : v ≤ d := le_max_right _ _
  have hpD : p n ≤ d*n^d+d :=
    (hu n).trans (Nat.add_le_add (Nat.mul_le_mul hUD (Nat.pow_le_pow_right hn0 hUD)) hUD)
  have hqD : q n ≤ d*n^d+d :=
    (hv n).trans (Nat.add_le_add (Nat.mul_le_mul hVD (Nat.pow_le_pow_right hn0 hVD)) hVD)
  have hmax : max (p n) (q n) + 1 ≤ (2*d+1)*n^d := by
    calc
      _ ≤ (d*n^d+d) + 1 := Nat.add_le_add_right (max_le hpD hqD) 1
      _ ≤ d*n^d + (d+1)*n^d := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn0)) _
      _ = _ := by ring
  have ha : a ≤ e := (le_max_right _ _).trans (le_max_left _ _)
  have he' : 2*d ≤ e := (le_max_left (2*d) a).trans (le_max_left _ _)
  have he : d*2 ≤ e := by simpa only [Nat.mul_comm d 2] using he'
  calc
    _ ≤ (max (p n) (q n) + 1)^2 := (Nat.pair_lt_max_add_one_sq _ _).le
    _ ≤ ((2*d+1)*n^d)^2 := Nat.pow_le_pow_left hmax _
    _ = a * n^(d*2) := by rw [mul_pow, ← pow_mul]
    _ ≤ e*n^e := Nat.mul_le_mul ha (Nat.pow_le_pow_right hn0 he)
    _ ≤ _ := Nat.le_add_right _ _
end HILL.PRG
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace HILL.PRG.EnumRowsMachine

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | count | seed | scratch | outRev | output
  deriving DecidableEq, Fintype

inductive Label
  | count | seedTag | seedBit | nextRow | row | restore | clearInput | clearSeed | emit
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))
private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next
private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  push .outRev true (push .outRev b next)

private def program : Label → Stmt
  | .count => pop .input (jump .seedTag) (fun b =>
    if b then push .count true (jump .count) else jump .seedTag)
  | .seedTag => pop .input (jump .nextRow) (fun b =>
    if b then jump .seedBit else jump .nextRow)
  | .seedBit => pop .input (jump .nextRow) (fun b => push .seed b (jump .seedTag))

  | .nextRow => pop .count (jump .clearInput) (fun _ => jump .row)
  | .row => pop .seed (push .outRev false (jump .restore))
    (fun b => emitBit b (push .scratch b (jump .row)))
  | .restore => pop .scratch (push .seed true (jump .nextRow))
    (fun b => push .seed b (jump .restore))
  | .clearInput => pop .input (jump .clearSeed) (fun _ => jump .clearInput)
  | .clearSeed => pop .seed (jump .emit) (fun _ => jump .clearSeed)
  | .emit => pop .outRev (.load (fun _ => none) .halt) (fun b => push .output b (jump .emit))

private def stk (r c x s rev out : Bits) : Tape → Bits
  | .input => r
  | .count => c
  | .seed => x
  | .scratch => s
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (r c x s rev out : Bits) : Cfg := ⟨some l, none, stk r c x s rev out⟩
private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .count
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev step := TM2.step program
private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n
private def one {x y : Cfg} (h : step x = some y) : Run x y 1 := ⟨⟨1, h⟩, le_rfl⟩
private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def readCount : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => ((readCount xs).1 + 1, (readCount xs).2)

private theorem readCount_size (w : Bits) : (readCount w).1 + (readCount w).2.length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [readCount]
    | true => simp only [readCount, List.length_cons]; omega

private theorem readCount_spec (j : ℕ) (w : Bits) :
    readCount (enc j w) = (j, w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((readCount (enc j w)).1 + 1, (readCount (enc j w)).2) = (j+1, w)
    rw [ih]

private def readSeed : Bits → Bits × Bits
  | true :: b :: xs => ((readSeed xs).1 ++ [b], (readSeed xs).2)
  | false :: xs => ([], xs)
  | _ => ([], [])

private theorem readSeed_size (w : Bits) : 2 * (readSeed w).1.length + (readSeed w).2.length ≤ w.length := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> decide
  | cons_cons a b xs ih _ =>
    cases a with
    | false => simp [readSeed]
    | true => simp only [readSeed, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

private theorem readSeed_spec (x r : Bits) :
    readSeed (quoteBits x ++ false :: r) = (x.reverse, r) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change ((readSeed (quoteBits xs ++ false :: r)).1 ++ [b],
      (readSeed (quoteBits xs ++ false :: r)).2) = (List.reverse (b :: xs), r)
    rw [ih, List.reverse_cons]


private def rows (x : Bits) : ℕ → List Bits
  | 0 => []
  | j + 1 => x :: rows (true :: x) j

private def formatted (x : Bits) (j : ℕ) : Bits :=
  encodeWords (rows x j)

def format (w : Bits) : Bits :=
  let c := readCount w
  let q := readSeed c.2
  formatted q.1 c.1

private theorem countTrue (w c : Bits) :
    step (cfg .count (true :: w) c [] [] [] []) = some (cfg .count w (true :: c) [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem countFalse (w c : Bits) :
    step (cfg .count (false :: w) c [] [] [] []) = some (cfg .seedTag w c [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem countEnd (c : Bits) :
    step (cfg .count [] c [] [] [] []) = some (cfg .seedTag [] c [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def countRun (w c : Bits) :
    let p := readCount w
    Run (cfg .count w c [] [] [] [])
      (cfg .seedTag p.2 (List.replicate p.1 true ++ c) [] [] [] []) (p.1 + 1) := by
  induction w generalizing c with
  | nil => exact one (countEnd c)
  | cons b w ih =>
    cases b with
    | false => exact one (countFalse w c)
    | true =>
      have hr (n : ℕ) : List.replicate n true ++ true :: c =
          List.replicate (n+1) true ++ c := by rw [List.replicate_add]; simp [List.append_assoc]
      simpa only [readCount, hr, Nat.add_comm 1 ((readCount w).1 + 1)] using
        seq (one (countTrue w c)) (ih (true :: c))

private theorem seedTagTrue (w c x : Bits) :
    step (cfg .seedTag (true :: w) c x [] [] []) = some (cfg .seedBit w c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedTagFalse (w c x : Bits) :
    step (cfg .seedTag (false :: w) c x [] [] []) = some (cfg .nextRow w c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedTagEnd (c x : Bits) :
    step (cfg .seedTag [] c x [] [] []) = some (cfg .nextRow [] c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedValue (b : Bool) (w c x : Bits) :
    step (cfg .seedBit (b :: w) c x [] [] []) = some (cfg .seedTag w c (b :: x) [] [] []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedValueEnd (c x : Bits) :
    step (cfg .seedBit [] c x [] [] []) = some (cfg .nextRow [] c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def seedRun (w c x : Bits) :
    let p := readSeed w
    Run (cfg .seedTag w c x [] [] [])
      (cfg .nextRow p.2 c (p.1 ++ x) [] [] []) (2 * p.1.length + 2) := by
  induction w using List.twoStepInduction generalizing x with
  | nil => exact relax (one (seedTagEnd c x)) (by decide)
  | singleton b =>
    cases b with
    | false => exact relax (one (seedTagFalse [] c x)) (by decide)
    | true =>
      change Run (cfg .seedTag [true] c x [] [] []) (cfg .nextRow [] c x [] [] []) (1 + 1)
      exact seq (one (seedTagTrue [] c x)) (one (seedValueEnd c x))
  | cons_cons a b xs ih _ =>
    cases a with
    | false =>
      change Run (cfg .seedTag (false :: b :: xs) c x [] [] [])
        (cfg .nextRow (b :: xs) c x [] [] []) 2
      exact relax (one (seedTagFalse (b :: xs) c x)) (by decide)
    | true =>
      have h := seq (seq (one (seedTagTrue (b :: xs) c x)) (one (seedValue b xs c x))) (ih (b :: x))
      have ht : 2 * ((readSeed xs).1 ++ [b]).length + 2 = 1+1+(2*(readSeed xs).1.length+2) := by
        simp only [List.length_append, List.length_singleton]; omega
      simpa only [readSeed, ht, List.append_assoc, List.singleton_append] using h


private theorem startRow (r c x rev : Bits) :
    step (cfg .nextRow r (true :: c) x [] rev []) =
      some (cfg .row r c x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem endRows (r x rev : Bits) :
    step (cfg .nextRow r [] x [] rev []) = some (cfg .clearInput r [] x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))


private theorem pairStep (b : Bool) (r c x s rev : Bits) :
    step (cfg .row r c (b :: x) s rev []) =
      some (cfg .row r c x (b :: s) (b :: true :: rev) []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem endPairs (r c s rev : Bits) :
    step (cfg .row r c [] s rev []) = some (cfg .restore r c [] s (false :: rev) []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))


private def pairRun (r c x s rev : Bits) :
    Run (cfg .row r c x s rev [])
      (cfg .restore r c [] (x.reverse ++ s)
        (false :: ((quoteBits x).reverse ++ rev)) []) (x.length+1) := by
  induction x generalizing s rev with
  | nil => exact one (endPairs r c s rev)
  | cons b x ih =>
    simpa only [quoteBits, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (x.length + 1)] using
      seq (one (pairStep b r c x s rev)) (ih (b :: s) (b :: true :: rev))

private theorem restoreStep (b : Bool) (r c x s rev : Bits) :
    step (cfg .restore r c x (b :: s) rev []) =
      some (cfg .restore r c (b :: x) s rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem restoreEnd (r c x rev : Bits) :
    step (cfg .restore r c x [] rev []) = some (cfg .nextRow r c (true :: x) [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def restoreRun (r c x s rev : Bits) :
    Run (cfg .restore r c x s rev [])
      (cfg .nextRow r c (true :: (s.reverse ++ x)) [] rev []) (s.length+1) := by
  induction s generalizing x with
  | nil => exact one (restoreEnd r c x rev)
  | cons b s ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (s.length + 1)] using seq (one (restoreStep b r c x s rev)) (ih (b :: x))


private def rowsRun (r x rev : Bits) (j : ℕ) :
    Run (cfg .nextRow r (List.replicate j true) x [] rev [])
      (cfg .clearInput r [] (List.replicate j true ++ x) [] ((formatted x j).reverse ++ rev) [])
      (j * (2*x.length + 2 + j) + 1) := by
  induction j generalizing x rev with
  | zero =>
    simpa only [Nat.zero_mul, Nat.zero_add, formatted, rows, encodeWords,
      List.flatMap_nil, List.reverse_nil, List.nil_append, List.replicate_zero] using one (endRows r x rev)
  | succ j ih =>
    let c := List.replicate j true
    let suf := false :: ((quoteBits x).reverse ++ rev)
    have hRestore :
        Run (cfg .restore r c [] x.reverse suf [])
          (cfg .nextRow r c (true :: x) [] suf []) (x.length+1) := by
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
        restoreRun r c [] x.reverse suf
    have hp :
        Run (cfg .row r c x [] rev [])
          (cfg .restore r c [] x.reverse suf []) (x.length+1) := by
      simpa only [List.append_nil, suf] using pairRun r c x [] rev
    have h := seq (seq (seq (one (startRow r c x rev)) hp) hRestore) (ih (true :: x) suf)
    have hTime : 1 + (x.length+1) + (x.length+1) + (j*(2*(x.length+1)+2+j)+1) =
        (j+1)*(2*x.length+2+(j+1))+1 := by ring
    have happ : List.replicate j true ++ true :: x = true :: (List.replicate j true ++ x) := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
    simpa only [c, suf, List.length_cons, List.replicate_succ, hTime, happ,
      formatted, rows, encodeWords, List.flatMap_cons, List.reverse_append, quoteBits,
      List.cons_append, List.nil_append, List.reverse_cons, List.reverse_singleton,
      List.append_assoc, List.singleton_append] using h

private theorem clearInputStep (b : Bool) (r x rev : Bits) :
    step (cfg .clearInput (b :: r) [] x [] rev []) =
      some (cfg .clearInput r [] x [] rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem clearInputEnd (x rev : Bits) :
    step (cfg .clearInput [] [] x [] rev []) = some (cfg .clearSeed [] [] x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def clearInputRun (r x rev : Bits) :
    Run (cfg .clearInput r [] x [] rev []) (cfg .clearSeed [] [] x [] rev []) (r.length+1) := by
  induction r with
  | nil => exact one (clearInputEnd x rev)
  | cons b r ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (r.length + 1)] using
      seq (one (clearInputStep b r x rev)) ih

private theorem clearSeedStep (b : Bool) (x rev : Bits) :
    step (cfg .clearSeed [] [] (b :: x) [] rev []) = some (cfg .clearSeed [] [] x [] rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem clearSeedEnd (rev : Bits) :
    step (cfg .clearSeed [] [] [] [] rev []) = some (cfg .emit [] [] [] [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def clearSeedRun (x rev : Bits) :
    Run (cfg .clearSeed [] [] x [] rev []) (cfg .emit [] [] [] [] rev []) (x.length+1) := by
  induction x with
  | nil => exact one (clearSeedEnd rev)
  | cons b x ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (x.length + 1)] using
      seq (one (clearSeedStep b x rev)) ih

private theorem emitStep (b : Bool) (rev out : Bits) :
    step (cfg .emit [] [] [] [] (b :: rev) out) = some (cfg .emit [] [] [] [] rev (b :: out)) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emitEnd (out : Bits) :
    step (cfg .emit [] [] [] [] [] out) = some (done out) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def emitRun (rev out : Bits) :
    Run (cfg .emit [] [] [] [] rev out) (done (rev.reverse ++ out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact one (emitEnd out)
  | cons b rev ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rev.length + 1)] using seq (one (emitStep b rev out)) (ih (b :: out))

private theorem quoteBits_length (x : Bits) : (quoteBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (true :: b :: quoteBits xs).length = _
    simp only [List.length_cons, ih]
    omega


private theorem formatted_length (x : Bits) (j : ℕ) :
    (formatted x j).length = j * (2*x.length+j) := by
  induction j generalizing x with
  | zero => simp [formatted, rows, encodeWords]
  | succ j ih =>
    change ((quoteBits x ++ [false]) ++ formatted (true :: x) j).length = _
    simp only [List.length_append, List.length_singleton, quoteBits_length, ih, List.length_cons, List.length_nil]
    ring

private def formatRun (w : Bits) :
    Run (cfg .count w [] [] [] [] []) (done (format w))
      ((w.length+1)*(10*w.length+10)) := by
  let p := readCount w
  let q := readSeed p.2
  let x := q.1
  let r := q.2
  let rest := List.replicate p.1 true ++ x
  let rev := (formatted x p.1).reverse
  have h1 : Run (cfg .count w [] [] [] [] [])
      (cfg .seedTag p.2 (List.replicate p.1 true) [] [] [] []) (p.1+1) := by
    simpa only [List.append_nil] using countRun w []
  have h2 : Run (cfg .seedTag p.2 (List.replicate p.1 true) [] [] [] [])
      (cfg .nextRow r (List.replicate p.1 true) x [] [] []) (2*x.length+2) := by
    simpa only [List.append_nil] using seedRun p.2 (List.replicate p.1 true) []

  have h3 : Run (cfg .nextRow r (List.replicate p.1 true) x [] [] [])
      (cfg .clearInput r [] rest [] rev []) (p.1*(2*x.length+2+p.1)+1) := by
    simpa only [List.append_nil] using rowsRun r x [] p.1
  have h6 : Run (cfg .emit [] [] [] [] rev []) (done (format w))
      (p.1*(2*x.length+p.1)+1) := by
    simpa only [rev, format, p, q, x, r, List.reverse_reverse, List.append_nil,
      List.length_reverse, formatted_length] using emitRun rev []
  have hp : p.1 + p.2.length ≤ w.length := readCount_size w
  have hq : 2*x.length + r.length ≤ p.2.length := readSeed_size p.2
  have hRest : rest.length = p.1 + x.length := by simp [rest]
  have hRowCost : p.1*(2*x.length+2+p.1) ≤ w.length*(3*w.length+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact relax (seq (seq (seq (seq (seq h1 h2) h3) (clearInputRun r rest rev))
    (clearSeedRun rest rev)) h6) (by nlinarith)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg .count w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .count w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

/-- Frame all indexed inputs while copying the shared seed once per row. -/
theorem format_polytime : PolyTimeComputable format := by
  let p : Polynomial ℕ :=
    (Polynomial.X + 1) * (Polynomial.C 10 * Polynomial.X + Polynomial.C 10)
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := p
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (p.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, p, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] using formatRun w


private theorem rows_eq (w : Bits) (k j : ℕ) :
    rows (enc j w) k = (List.range k).map (fun i => enc (j+i) w) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [rows, show true :: enc j w = enc (j+1) w by rfl, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2
    funext i
    rw [show j + 1 + i = j + i.succ by omega]

theorem format_spec (j : ℕ) (w : Bits) :
    format (enc j (quoteBits (enc 0 w).reverse ++ [false])) =
      encodeWords ((List.finRange j).map (fun i => enc i.val w)) := by
  simp only [format, readCount_spec, readSeed_spec _ [], List.reverse_reverse, formatted,
    rows_eq, Nat.zero_add]
  rw [show (fun i : Fin j => enc i.val w) = (fun i => enc i w) ∘ Fin.val from rfl,
    ← List.map_map, show (List.finRange j).map Fin.val = List.range j by
      apply List.ext_getElem <;> simp]

end
end HILL.PRG.EnumRowsMachine

namespace HILL.PRG.Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder

variable {α β : Type} {i x y : α → Bits} {m n k : α → ℕ}

/-- A uniform TM2 certificate over a structured, possibly dependent input domain. -/
def R (i x : α → Bits) : Prop :=
  ∃ M : Bits → Bits, PolyTimeComputable M ∧ ∀ a, M (i a) = x a

def N (i : α → Bits) (n : α → ℕ) : Prop :=
  R i (fun a => List.replicate (n a) true)

theorem R.congr (h : R i x) (e : ∀ a, x a = y a) : R i y :=
  (funext e : x = y) ▸ h

theorem N.congr (h : N i m) (e : ∀ a, m a = n a) : N i n :=
  (funext e : m = n) ▸ h

theorem R.input (i : α → Bits) : R i i :=
  ⟨id,polytime_idWord,fun _ => rfl⟩

theorem R.const (i : α → Bits) (v : Bits) : R i (fun _ => v) :=
  ⟨_,polytime_constWord v,fun _ => rfl⟩

theorem N.const (i : α → Bits) (c : ℕ) : N i (fun _ => c) :=
  R.const i (List.replicate c true)

theorem R.run (h : R i x) {M : Bits → Bits} (hM : PolyTimeComputable M) :
    R i (fun a => M (x a)) := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨_,polytime_comp hA hM,fun a => congrArg M (he a)⟩

theorem R.append (hx : R i x) (hy : R i y) : R i (fun a => x a ++ y a) := by
  obtain ⟨A,hA,he⟩ := hx
  obtain ⟨B,hB,hf⟩ := hy
  exact ⟨_,polytime_append hA hB,fun a => congrArg₂ (· ++ ·) (he a) (hf a)⟩

theorem R.bind {p q : β → Bits} (h : R p q) (f : α → β) (hp : R i (fun a => p (f a))) :
    R i (fun a => q (f a)) := by
  obtain ⟨A,hA,he⟩ := h
  exact (hp.run hA).congr fun a => he _

theorem R.len (h : R i x) : N i (fun a => (x a).length) := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨_,polytime_unary_product hA (polytime_constWord [true]),fun a => ?_⟩
  simp [he]

theorem N.word (h : N i n) : R i (fun a => List.replicate (n a) true) := h

theorem N.add (hm : N i m) (hn : N i n) : N i (fun a => m a + n a) :=
  (hm.word.append hn.word).congr (fun _ => (List.replicate_add ..).symm)

theorem N.mul (hm : N i m) (hn : N i n) : N i (fun a => m a * n a) := by
  obtain ⟨A,hA,he⟩ := hm
  obtain ⟨B,hB,hf⟩ := hn
  refine ⟨_,polytime_unary_product hA hB,fun a => ?_⟩
  simp only [he,hf,List.length_replicate]

theorem N.enc (hn : N i n) (hx : R i x) : R i (fun a => HILL.PRG.enc (n a) (x a)) :=
  hn.word.append ((R.const i [false]).append hx)

theorem N.encA (hn : N i n) (hm : N i m) (hx : R i x) :
    R i (fun a => encAdvice (n a) (m a) (x a)) :=
  hn.enc (hm.enc hx)

theorem R.first (h : R i (fun a => enc (n a) (x a))) : N i n :=
  (h.run unaryParameter_polytime).congr (fun _ => unaryParameter_replicate _ _)

theorem R.rest (h : R i (fun a => enc (n a) (x a))) : R i x :=
  (h.run dropUnary_polytime).congr (fun _ => dropUnary_replicate _ _)

theorem R.drop (hx : R i x) (hn : N i n) : R i (fun a => (x a).drop (n a)) :=
  ((hn.enc hx).run DropPrefix.run_polytime).congr (fun _ => DropPrefix.run_replicate _ _)

theorem R.take (hx : R i x) (hn : N i n) (hle : ∀ a, n a ≤ (x a).length) :
    R i (fun a => (x a).take (n a)) :=
  ((hn.enc hx).run takeUnary_polytime).congr (fun a => takeUnary_replicate _ _ (hle a))

theorem N.sub (hm : N i m) (hn : N i n) : N i (fun a => m a - n a) :=
  (hm.word.drop hn).len.congr (by simp)

theorem R.bit (hx : R i x) (hn : N i n) (hlt : ∀ a, n a < (x a).length) :
    R i (fun a => [(x a)[n a]'(hlt a)]) := by
  refine ((hx.drop hn).take (N.const i 1) (fun a => ?_)).congr (fun a => ?_)
  · simp only [List.length_drop]; have := hlt a; omega
  · rw [List.drop_eq_getElem_cons (hlt a)]; rfl

abbrev Row (k : α → ℕ) := Σ a, Fin (k a)
def rowIn (i : α → Bits) (k : α → ℕ) (p : Row k) := enc p.2.val (i p.1)

theorem R.lift (h : R i x) (k : α → ℕ) :
    R (rowIn i k) (fun p => x p.1) :=
  h.bind Sigma.fst ((R.input (rowIn i k)).run dropUnary_polytime |>.congr fun p =>
    dropUnary_replicate p.2.val (i p.1))

theorem N.lift (h : N i n) (k : α → ℕ) :
    N (rowIn i k) (fun p => n p.1) := h.word.lift k

theorem N.index (i : α → Bits) (k : α → ℕ) :
    N (rowIn i k) (fun p => p.2.val) :=
  ((R.input (rowIn i k)).run unaryParameter_polytime).congr (fun p =>
    unaryParameter_replicate p.2.val (i p.1))

theorem R.flat {f : (a : α) → Fin (k a) → Bits} (hk : N i k)
    (hf : R (rowIn i k) (fun a => f a.1 a.2)) :
    R i (fun a => (List.finRange (k a)).flatMap (f a)) := by
  obtain ⟨M,hM,he⟩ := hf
  have hb : BatchCallsContract := batch_calls_polytime
  obtain ⟨B,hB,hbe⟩ := plainBatchCalls_of_batchCalls hb
    (M ∘ splitAdviceHeader false) (polytime_comp (splitAdviceHeader_polytime false) hM)
  have hx := (((N.const i 0).enc (R.input i)).run reverseWord_polytime).run quoteBits_polytime
  have hr := (hk.enc (hx.append (R.const i [false]))).run EnumRowsMachine.format_polytime
  refine (((N.const i 0).encA (N.const i 0) hr).run hB).congr (fun a => ?_)
  rw [EnumRowsMachine.format_spec, hbe, List.map_map]
  simp only [Function.comp_def, splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false]
  have hh : (fun j : Fin (k a) => M (enc j.val (i a))) = f a :=
    funext fun j => he ⟨a,j⟩
  rw [hh, List.flatMap_def]

end HILL.PRG.Realizes
namespace HILL.PRG.Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder
open scoped Classical

variable {α : Type} {i x y : α → Bits} {m n k : α → ℕ} {P Q : α → Prop}

def Test (i : α → Bits) (P : α → Prop) : Prop :=
  N i (fun a => if P a then 1 else 0)

theorem N.sum {f : (a : α) → Fin (k a) → ℕ} (hk : N i k)
    (hf : N (rowIn i k) (fun a => f a.1 a.2)) :
    N i (fun a => ∑ j, f a j) := by
  refine (R.flat (f := fun a j => List.replicate (f a j) true) hk hf.word).len.congr ?_
  intro a
  rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [List.length_replicate]

theorem Test.num (h : Test i P) :
    N i (fun a => if P a then 1 else 0) := h

theorem Test.congr (h : Test i P) (e : ∀ a, P a ↔ Q a) : Test i Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h

theorem Test.not (hp : Test i P) : Test i (fun a => ¬P a) :=
  ((N.const i 1).sub hp.num).congr (by intro a; by_cases h : P a <;> simp [h])

theorem Test.and (hp : Test i P) (hq : Test i Q) : Test i (fun a => P a ∧ Q a) :=
  (hp.num.mul hq.num).congr (by intro a; by_cases h : P a <;> simp [h])

theorem Test.ex {p : (a : α) → Fin (k a) → Prop} (hk : N i k)
    (hp : Test (rowIn i k) (fun a => p a.1 a.2)) : Test i (fun a => ∃ j, p a j) := by
  have h := N.sum (f := fun a j => if p a j then 1 else 0) hk hp.num
  have h0 : Test i (fun a => ¬ ∃ j, p a j) := by
    refine ((N.const i 1).sub h).congr ?_
    intro a
    by_cases h : ∃ j, p a j
    · rw [if_neg (not_not.mpr h)]
      obtain ⟨j,hj⟩ := h
      exact Nat.sub_eq_zero_of_le ((show 1 ≤ if p a j then 1 else 0 by simp [hj]).trans
        (Finset.single_le_sum (f := fun j => if p a j then 1 else 0) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ j)))
    · simp [show ∀ j, ¬ p a j from not_exists.mp h]
  exact h0.not.congr (fun a => not_not)

theorem N.eq_zero (hm : N i m) : Test i (fun a => m a = 0) :=
  ((N.const i 1).sub hm).congr (by intro a; split <;> omega)

theorem N.le (hm : N i m) (hn : N i n) : Test i (fun a => m a ≤ n a) :=
  (hm.sub hn).eq_zero.congr (fun _ => Nat.sub_eq_zero_iff_le)

theorem N.eq (hm : N i m) (hn : N i n) : Test i (fun a => m a = n a) :=
  ((hm.le hn).and (hn.le hm)).congr (fun _ => le_antisymm_iff.symm)

theorem N.dvd (hm : N i m) (hn : N i n) : Test i (fun a => m a ∣ n a) := by
  let l := fun a => n a + 1
  have hl : N i l := hn.add (N.const i 1)
  have he := Test.ex (p := fun a j => n a = m a * j.val) hl
    ((hn.lift l).eq ((hm.lift l).mul (N.index i l)))
  refine he.congr ?_
  intro a
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.val,hj⟩
  · rintro ⟨j,hj⟩
    by_cases h : n a = 0
    · exact ⟨⟨0,Nat.succ_pos _⟩,by simp [h]⟩
    · have h' : m a ≠ 0 := fun e => h (by simp [hj,e])
      have hj' : j ≤ n a := hj ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h')
      exact ⟨⟨j,Nat.lt_succ_of_le hj'⟩,hj⟩

theorem N.powTwo (hn : N i n) : Test i (fun a => ∃ j : ℕ, n a = 2^j) := by
  let l := fun a => n a + 1
  have hl : N i l := hn.add (N.const i 1)
  have d := N.index i l
  have he := Test.ex (p := fun a j => (2 ≤ j.val ∧ j.val ∣ n a) ∧ ¬ 2 ∣ j.val) hl
    ((((N.const _ 2).le d).and (d.dvd (hn.lift l))).and ((N.const _ 2).dvd d).not)
  refine (hn.eq_zero.not.and he.not).congr ?_
  intro a
  constructor
  · rintro ⟨ha,hno⟩
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd ha ?_⟩
    intro q hq hd
    apply (hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp
    exact of_not_not fun h => hno ⟨⟨q,Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd)⟩,⟨hq.two_le,hd⟩,h⟩
  · rintro ⟨j,hj⟩
    refine ⟨by rw [hj]; positivity, ?_⟩
    rintro ⟨d,⟨hd,hd'⟩,hd2⟩
    rw [hj] at hd'
    obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
    cases b with
    | zero => simp [hb] at hd
    | succ b => exact hd2 (by rw [hb,pow_succ]; exact dvd_mul_left _ _)

theorem countPowers (n : ℕ) :
    (∑ j : Fin n, if ∃ a : ℕ, j.val = 2^a then 1 else 0) = Nat.clog 2 n := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  symm
  rw [← Finset.card_range (Nat.clog 2 n)]
  refine Finset.card_bij (fun j hj => ⟨2^j,
    Nat.pow_lt_of_lt_clog (Finset.mem_range.mp hj)⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩
  · intro j hj k hk he
    exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective (congrArg Fin.val he)
  · intro d hd
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hd).2
    have he : 2^j < n := hj ▸ d.isLt
    exact ⟨j, Finset.mem_range.mpr ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr he),
      Fin.ext hj.symm⟩

theorem N.clog (hn : N i n) : N i (fun a => Nat.clog 2 (n a)) :=
  (N.sum (f := fun a j => if ∃ b : ℕ, j.val = 2^b then 1 else 0) hn
    (N.index i n).powTwo.num).congr (fun _ => countPowers _)

theorem R.mask (hp : Test i P) (hx : R i x) : R i (fun a => if P a then x a else []) := by
  refine (hx.take (hp.num.mul hx.len) (fun a => ?_)).congr (fun a => ?_)
  · by_cases h : P a <;> simp [h]
  · by_cases h : P a <;> simp [h]

theorem R.ite (hp : Test i P) (hx : R i x) (hy : R i y) :
    R i (fun a => if P a then x a else y a) :=
  ((R.mask hp hx).append (R.mask hp.not hy)).congr (by intro a; by_cases h : P a <;> simp [h])

theorem R.and {f g : α → Bool} (hf : R i (fun a => [f a])) (hg : R i (fun a => [g a])) :
    R i (fun a => [f a && g a]) := by
  have hp := (hf.append (R.const i [false])).run unaryParameter_polytime
  have ht : Test i (fun a => f a = true) :=
    hp.len.congr (fun a => by cases e : f a <;> simp only [e, Bool.false_eq_true, if_true, if_false] <;> rfl)
  exact (R.ite ht hg (R.const i [false])).congr (by intro a; cases e : f a <;> simp [e])

end HILL.PRG.Realizes

namespace HILL.PRG

theorem mem_cube_iff_length {x : Bits} {T : ℕ} : x ∈ cube T ↔ x.length = T := by
  unfold cube Levin2003.cube
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · intro h
    subst T
    exact ⟨fun i => x[i.val], List.ofFn_getElem⟩

namespace Blocks

def flatten {k : ℕ} (xs : Fin k → Bits) : Bits := (List.ofFn xs).flatten

def block {k : ℕ} (T : ℕ) (x : Bits) (i : Fin k) : Bits :=
  (x.drop (i.val * T)).take T

theorem flatten_length {k T : ℕ} (xs : Fin k → Bits)
    (hx : ∀ i, (xs i).length = T) : (flatten xs).length = k * T := by
  induction k with
  | zero => simp [flatten]
  | succ k ih =>
    simp only [flatten, List.ofFn_succ, List.flatten_cons, List.length_append, hx]
    rw [← flatten, ih _ (fun i => hx i.succ), Nat.succ_mul, Nat.add_comm]

theorem block_length {k T : ℕ} {x : Bits} (h : x.length = k * T) (i : Fin k) :
    (block T x i).length = T := by
  have hbound : (i.val + 1) * T ≤ k * T := Nat.mul_le_mul_right T i.isLt
  rw [Nat.add_mul, one_mul] at hbound
  simpa [block, h] using (Nat.min_eq_left (show T ≤ k * T - i.val * T by omega))

theorem block_flatten {k T : ℕ} (xs : Fin k → Bits)
    (hx : ∀ i, (xs i).length = T) (i : Fin k) : block T (flatten xs) i = xs i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [block, flatten, List.ofFn_succ] using
        List.take_left' (l₂ := flatten (fun i : Fin k => xs i.succ)) (hx 0)
    · have hdrop : (flatten xs).drop T = flatten (fun i : Fin k => xs i.succ) := by
        simpa [flatten, List.ofFn_succ] using
          List.drop_left' (l₂ := flatten (fun i : Fin k => xs i.succ)) (hx 0)
      change ((flatten xs).drop ((j.val + 1) * T)).take T = xs j.succ
      rw [Nat.add_mul, one_mul, Nat.add_comm (j.val * T) T, ← List.drop_drop, hdrop]
      exact ih _ (fun i => hx i.succ) j

end Blocks
namespace Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder
open scoped Classical

variable {α : Type} {i x y : α → Bits} {m n k : α → ℕ} {P : α → Prop}

theorem R.cases (hp : Test i P)
    (ht : R (fun a : {a // P a} => i a) (fun a => x a))
    (hf : R (fun a : {a // ¬ P a} => i a) (fun a => x a)) : R i x := by
  obtain ⟨A,hA,eA⟩ := ht
  obtain ⟨B,hB,eB⟩ := hf
  refine (R.ite hp ((R.input i).run hA) ((R.input i).run hB)).congr ?_
  intro a
  split
  · next h => exact eA ⟨a,h⟩
  · next h => exact eB ⟨a,h⟩

theorem R.wordTest (hx : R i x) (v : Bits) : Test i (fun a => x a = v) := by
  induction v generalizing x with
  | nil => exact hx.len.eq_zero.congr (fun _ => List.length_eq_zero_iff)
  | cons b v ih =>
    have hp := (hx.run unaryParameter_polytime).len.eq_zero
    have htail := ih (hx.drop (N.const i 1))
    have hhead (w : Bits) :
        (unaryParameter w).length = 0 ↔ w.head? ≠ some true := by
      cases w with
      | nil => simp [unaryParameter,rewriteStatefulFlatMap,rewriteStatefulFlatMapFrom]; rfl
      | cons c w =>
        cases c with
        | false =>
          rw [show unaryParameter (false :: w) = [] from unaryParameter_replicate 0 w]
          simp
        | true =>
          change (true :: _).length = 0 ↔ _
          simp
    cases b with
    | false =>
      refine ((hx.len.eq_zero.not.and hp).and htail).congr ?_
      intro a
      rw [hhead]
      cases x a with
      | nil => simp
      | cons b xs => cases b <;> simp
    | true =>
      refine (hp.not.and htail).congr ?_
      intro a
      rw [hhead]
      cases x a with
      | nil => simp
      | cons b xs => cases b <;> simp

theorem R.table (s : Finset Bits) (f : Bits → Bits) :
    ∃ M : Bits → Bits, PolyTimeComputable M ∧ ∀ w ∈ s, M w = f w := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,polytime_idWord,fun w hw => False.elim (Finset.notMem_empty _ hw)⟩
  | @insert v s hv ih =>
    obtain ⟨M,hM,he⟩ := ih
    obtain ⟨A,hA,h⟩ := R.ite ((R.input (id : Bits → Bits)).wordTest v)
      (R.const _ (f v)) ((R.input _).run hM)
    refine ⟨A,hA,fun w hw => ?_⟩
    change A (id w) = f w
    rw [h]
    simp only [id_eq]
    split
    · next h => rw [h]
    · next h => exact he w ((Finset.mem_insert.mp hw).resolve_left h)

theorem R.finite (x : α → Bits) (d : ℕ) (hd : ∀ a, (i a).length = d)
    (hinj : Function.Injective i) : R i x := by
  classical
  let table := fun w => if h : ∃ a, i a = w then x h.choose else []
  obtain ⟨M,hM,he⟩ := R.table (cube d) table
  refine ⟨M,hM,fun a => ?_⟩
  rw [he _ (mem_cube_iff_length.mpr (hd a))]
  have ha : ∃ b, i b = i a := ⟨a,rfl⟩
  simp only [table, dif_pos ha, hinj ha.choose_spec]

theorem R.split (h : R i (fun a => x a ++ y a)) (hn : N i n)
    (hx : ∀ a, (x a).length = n a) : R i x ∧ R i y := by
  refine ⟨(h.take hn ?_).congr (fun a => List.take_left' (hx a)),
    (h.drop hn).congr (fun a => List.drop_left' (hx a))⟩
  simp [hx]

def join {k : ℕ} (g : Fin k → Bits) : Bits := (List.finRange k).flatMap g

theorem join_eq {k : ℕ} (g : Fin k → Bits) : join g = Blocks.flatten g := by
  rw [join, List.flatMap_def, Blocks.flatten, List.ofFn_eq_map]

theorem join_len {k n : ℕ} (g : Fin k → Bits) (hg : ∀ j, (g j).length = n) :
    (join g).length = k*n := by
  rw [join_eq]; exact Blocks.flatten_length g hg

theorem R.chunk {g : (a : α) → Fin (k a) → Bits} (h : R i (fun a => join (g a)))
    (hn : N i n) (hg : ∀ a j, (g a j).length = n a) :
    R (rowIn i k) (fun p => g p.1 p.2) := by
  have hl := (h.lift k).drop ((N.index i k).mul (hn.lift k))
  refine (hl.take (hn.lift k) ?_).congr ?_
  · intro p
    rw [List.length_drop, join_len _ (hg p.1)]
    have := Nat.mul_le_mul_right (n p.1) p.2.isLt
    rw [Nat.succ_mul] at this
    omega
  · intro p
    rw [join_eq]
    exact Blocks.block_flatten (g p.1) (hg p.1) p.2

theorem R.ofFn {f : (a : α) → Fin (k a) → Bool} (hk : N i k)
    (hf : R (rowIn i k) (fun a => [f a.1 a.2])) :
    R i (fun a => List.ofFn (f a)) := by
  refine (R.flat (f := fun a j => [f a j]) hk hf).congr ?_
  intro a
  rw [List.ofFn_eq_map]
  induction List.finRange (k a) with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem N.repeatFalse (hn : N i n) : R i (fun a => List.replicate (n a) false) := by
  refine (R.flat (f := fun _ _ => [false]) hn (R.const _ [false])).congr ?_
  intro a
  generalize h : List.finRange (n a) = l
  have he : l.length = n a := by rw [← h]; simp
  conv_rhs => rw [← he]
  clear h he
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.length_cons, List.replicate_succ]
    rw [ih]

theorem R.pad (h : R i x) (hn : N i n) (hle : ∀ a, (x a).length ≤ n a) :
    R i (fun a => padTo (x a) (n a)) := by
  refine (h.append (hn.sub h.len).repeatFalse).congr ?_
  intro a
  rw [padTo, List.take_of_length_le (hle a)]

theorem R.ofFnBit {f : (a : α) → Fin (k a) → Bool} (hf : R i (fun a => List.ofFn (f a))) :
    R (rowIn i k) (fun p => [f p.1 p.2]) := by
  refine ((hf.lift k).bit (N.index i k) (by intro p; simp)).congr ?_
  intro p
  simp

theorem countIP {k : ℕ} (f g : Fin k → Bool) :
    (∑ j, if f j && g j then 1 else 0) =
    (((List.ofFn f).zip (List.ofFn g)).filter (fun z => z.1 && z.2)).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.filter_cons]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    split <;> simp_all [Nat.add_comm]

theorem R.ip {f g : (a : α) → Fin (k a) → Bool} (hk : N i k)
    (hf : R i (fun a => List.ofFn (f a))) (hg : R i (fun a => List.ofFn (g a))) :
    R i (fun a => [HILL.PRG.ip (List.ofFn (f a)) (List.ofFn (g a))]) := by
  have hc := hf.ofFnBit.and hg.ofFnBit
  have ht := hc.wordTest [true]
  have hh := N.sum (f := fun a j => if f a j && g a j then 1 else 0) hk
    (ht.num.congr (by intro p; simp))
  refine (R.ite ((N.const i 2).dvd hh) (R.const i [false]) (R.const i [true])).congr ?_
  intro a
  rw [HILL.PRG.ip, countIP, Nat.dvd_iff_mod_eq_zero]
  split
  · next h => simp [h]
  · next h =>
    simp only [List.cons.injEq, and_true, eq_comm (a := true), beq_iff_eq]
    omega

end Realizes
end HILL.PRG
open HILL.PRG
namespace HILL.PRG.AuxGL

/- Finite averaging lemmas adapted from kmehltretter82, Prove2Me
submission 60ed1103-ce11-4840-9993-39c0c8f7a32d (Apache 2.0). -/
private theorem acceptProb_bounds (A : Adv) (n : ℕ) (a : ℕ → ℕ) (y : Bits) :
    0 ≤ acceptProb A n a y ∧ acceptProb A n a y ≤ 1 := by
  unfold acceptProb uniformProb
  constructor
  · positivity
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
theorem mem_cube_length (w : Bits) (n : ℕ) :
    w ∈ cube n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · intro hw
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

theorem sum_lawOn_mul {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β)
    (hY : ∀ x ∈ S, f x ∈ Y) (payoff : β → ℝ) :
    ∑ y ∈ Y, lawOn S f y * payoff y = (∑ x ∈ S, payoff (f x)) / S.card := by
  classical
  have hWeight (y : β) : ((S.filter fun x => f x = y).card : ℝ) * payoff y =
      ∑ x ∈ S, if f x = y then payoff y else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [lawOn, div_mul_eq_mul_div, hWeight, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  simp [Finset.sum_ite_eq, hY x hx]

theorem uniformProb_eq_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (e : α → Prop) [DecidablePred e] :
    uniformProb S e = (∑ x ∈ S, if e x then (1 : ℝ) else 0) / S.card := by
  simp [uniformProb]

theorem uniformProb_product_average {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (e : α → β → Prop) [∀ x, DecidablePred (e x)] :
    uniformProb (S ×ˢ T) (fun p => e p.1 p.2) =
      (∑ x ∈ S, uniformProb T (e x)) / S.card := by
  simp only [uniformProb_eq_sum, Finset.sum_product, Finset.card_product, Nat.cast_mul,
    Finset.sum_div, div_div, mul_comm]

private noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

private theorem avg_congr {α : Type*} (S : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ S, f x = g x) : avg S f = avg S g := by
  unfold avg
  exact congrArg (· / (S.card : ℝ)) (Finset.sum_congr rfl h)

private theorem avg_const {α : Type*} (S : Finset α) (hS : S.Nonempty) (c : ℝ) :
    avg S (fun _ => c) = c := by
  have h : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp [avg, nsmul_eq_mul, h, mul_comm]

private theorem avg_product {α β : Type*} (S : Finset α) (T : Finset β) (f : α × β → ℝ) :
    avg (S ×ˢ T) f = avg S (fun x => avg T (fun y => f (x, y))) := by
  simp only [avg, Finset.sum_product, Finset.card_product, Nat.cast_mul, Finset.sum_div, div_div, mul_comm]

private theorem avg_swap {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    avg S (fun x => avg T (fun y => f x y)) =
      avg T (fun y => avg S (fun x => f x y)) := by
  simp only [avg, Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000

abbrev B := ZMod 2
abbrev V (n : ℕ) := Fin n → B
abbrev Mat (n k : ℕ) := (Fin k → V n) × V n
abbrev Guess (k : ℕ) := V k × B

def bit (b : B) := decide (b.val = 1)
def field (b : Bool) : B := if b then 1 else 0
theorem field_bit : ∀ b : B, field (bit b) = b := by decide
theorem bit_field : ∀ b : Bool, bit (field b) = b := by decide
theorem bit_add : ∀ x y : B, bit (x+y) = (bit x ^^ bit y) := by decide
theorem double_zero : ∀ x : B, x + x = 0 := by decide
theorem field_true : field true = 1 := rfl
theorem field_false : field false = 0 := rfl

variable {k n m : ℕ}
def vec (x : V n) := List.ofFn (fun i => bit (x i))
@[simp] theorem vec_length (x : V n) : (vec x).length = n := List.length_ofFn
@[simp] theorem vec_mem (x : V n) : vec x ∈ cube n :=
  (mem_cube_length _ _).mpr (vec_length _)
theorem vec_inj : Function.Injective (@vec n) := by
  intro x y h
  funext i
  have hi := congrFun (List.ofFn_injective h) i
  simpa only [field_bit] using congrArg field hi
theorem cube_vec : cube n = Finset.univ.image (@vec n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨fun i => field (f i),Finset.mem_univ _,by simp [vec,bit_field]⟩
  · intro hx
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hx
    exact vec_mem f
theorem cube_card (n : ℕ) : (cube n).card = 2^n := by
  rw [cube_vec,Finset.card_image_of_injective _ vec_inj,Finset.card_univ]
  simp [V,B,Fintype.card_fun,ZMod.card]
theorem cube_nonempty (n : ℕ) : (cube n).Nonempty := ⟨_,vec_mem 0⟩

noncomputable def mean {α : Type} [Fintype α] (f : α → ℝ) := avg Finset.univ f
theorem cube_avg (n : ℕ) (f : Bits → ℝ) :
    avg (cube n) f = mean (fun x : V n => f (vec x)) := by
  unfold mean avg
  rw [cube_vec,Finset.sum_image vec_inj.injOn, Finset.card_image_of_injective _ vec_inj]

def dot (x y : V n) : B := ∑ j, x j * y j

theorem ip_vec (x y : V n) : ip (vec x) (vec y) = bit (dot x y) := by
  have h : dot x y = ((∑ j, if bit (x j) && bit (y j) then 1 else 0 : ℕ) : B) := by
    unfold dot
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (by decide : ∀ a b : B, a*b = ((if bit a && bit b then 1 else 0 : ℕ) : B)) _ _
  unfold ip vec
  rw [← Realizes.countIP, h]
  simp only [bit, ZMod.val_natCast, beq_iff_eq, decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem dot_add (x y z : V n) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]

def unitV (j : Fin n) : V n := fun l => if l = j then 1 else 0
theorem dot_unit (x : V n) (j : Fin n) : dot x (unitV j) = x j := by
  simp [dot,unitV]

def coeff (i : ℕ) : V k := fun j => field (i.testBit j.val)
def mask (R : Mat n k) (i : ℕ) : V n :=
  fun j => R.2 j + dot (coeff i) (fun l => R.1 l j)
theorem mask_add (R S : Mat n k) (i : ℕ) : mask (R+S) i = mask R i + mask S i := by
  funext j
  simp [mask,dot,mul_add,Finset.sum_add_distrib]
  abel
theorem dot_mask (R : Mat n k) (x : V n) (i : ℕ) :
    dot x (mask R i) = dot x R.2 + dot (coeff i) (fun l => dot x (R.1 l)) := by
  simp only [mask,dot,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := Fin k))]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring
end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
set_option maxHeartbeats 600000
variable {k n m : ℕ}

theorem mask_pair (i j : Fin m) (hm : m ≤ 2^k) (h : i ≠ j)
    (u v : V n) : ∃ S : Mat n k, mask S i = u ∧ mask S j = v := by
  have hb : ∃ l : Fin k, i.val.testBit l ≠ j.val.testBit l := by
    by_contra! hn
    refine h (Fin.ext (Nat.eq_of_testBit_eq (fun l => ?_)))
    by_cases hl : l < k
    · exact hn ⟨l,hl⟩
    have hM := hm.trans (Nat.pow_le_pow_right (by decide) (not_lt.mp hl))
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hM), Nat.testBit_lt_two_pow (j.isLt.trans_le hM)]
  obtain ⟨l,hl⟩ := hb
  let F : Fin k → V n := fun t => if t = l then v-u else 0
  have eval (x : V n) (a : ℕ) (b : Fin n) :
      mask (F,x) a b = x b + (if a.testBit l then v b - u b else 0) := by
    simp only [mask,dot,F]
    rw [Finset.sum_eq_single l]
    · cases h : a.testBit l <;> simp [coeff,h,field]
    · intro t _ ht
      simp [ht]
    · simp
  refine ⟨(F,if i.val.testBit l then v else u), ?_, ?_⟩
  all_goals
    funext b
    rw [eval]
    cases hi : i.val.testBit l <;> cases hj : j.val.testBit l <;>
      simp_all [show ∀ z : B, z + (z - u b) = u b from fun z => by
        rw [← add_sub_assoc,double_zero,zero_sub]; exact neg_eq_iff_add_eq_zero.mpr (double_zero _)]
 
theorem mean_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := avg_const _ Finset.univ_nonempty c

theorem mean_translate {α : Type} [Fintype α] [AddCommGroup α] (f : α → ℝ) (t : α) :
    mean (fun w => f (w+t)) = mean f := by
  unfold mean avg
  rw [show (∑ w, f (w+t)) = ∑ w, f w from Equiv.sum_comp (Equiv.addRight t) f]

theorem mean_surj {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β]
    (g : α → β) (hadd : ∀ x y, g (x+y) = g x + g y) (hs : Function.Surjective g)
    (f : β → ℝ) : mean (fun x => f (g x)) = mean f := by
  have step (t : β) : mean (fun x => f (t + g x)) = mean (fun x => f (g x)) := by
    obtain ⟨a,rfl⟩ := hs t
    simp_rw [← hadd, add_comm a]
    exact mean_translate (fun x => f (g x)) a
  calc
    _ = mean (fun t : β => mean (fun x => f (t + g x))) := by simp_rw [step]; rw [mean_const]
    _ = mean (fun x => mean (fun t => f (t + g x))) := avg_swap _ _ (fun t x => f (t + g x))
    _ = _ := by simp_rw [mean_translate]; rw [mean_const]

theorem mask_mean (i : ℕ) (k : ℕ) (f : V n → ℝ) :
    mean (fun R : Mat n k => f (mask R i)) = mean f := by
  apply mean_surj _ (fun x y => mask_add x y i)
  intro y
  exact ⟨(0,y),by funext a; simp [mask,dot]⟩

theorem mask_pair_mean (i j : Fin m) (hm : m ≤ 2^k) (h : i ≠ j)
    (f g : V n → ℝ) :
    mean (fun R : Mat n k => f (mask R i) * g (mask R j)) = mean f * mean g := by
  have surj : Function.Surjective (fun R : Mat n k => (mask R i, mask R j)) := by
    rintro ⟨u,v⟩
    obtain ⟨t,h1,h2⟩ := mask_pair i j hm h u v
    exact ⟨t,Prod.ext h1 h2⟩
  refine (mean_surj _ (fun x y => Prod.ext (mask_add x y i) (mask_add x y j)) surj
    (fun z => f z.1 * g z.2)).trans ?_
  simp [mean,avg,Fintype.sum_prod_type,Fintype.card_prod,← Finset.mul_sum,
    ← Finset.sum_mul,div_mul_div_comm]

end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
set_option maxHeartbeats 800000
variable {k n m : ℕ}
variable {α β : Type} [Fintype α] [Fintype β]

theorem mean_le {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem mean_sum (f : α → β → ℝ) :
    mean (fun x => ∑ j, f x j) = ∑ j, mean (fun x => f x j) := by
  simp only [mean,avg,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean_sub (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp [mean,avg,Finset.sum_sub_distrib,sub_div]

theorem mean_le_abs (f : α → ℝ) : |mean f| ≤ mean (fun i => |f i|) := by
  unfold mean avg
  rw [abs_div,abs_of_nonneg (a := ((Finset.univ (α := α)).card : ℝ)) (Nat.cast_nonneg (Finset.univ (α := α)).card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)

theorem mean_variance (m : ℕ) (hm : m ≤ 2^k) (hm0 : 0 < m)
    (f : V n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    mean (fun R : Mat n k =>
      (mean (fun i : Fin m => f (mask R i)) - mean f)^2) ≤ 4 / m := by
  let g := fun x => f x - mean f
  have hg : mean g = 0 := by rw [show g = fun x => f x - mean f from rfl,mean_sub,mean_const,sub_self]
  have hfm : |mean f| ≤ 1 := (mean_le_abs f).trans
      ((mean_le hf).trans (le_of_eq (mean_const 1)))
  have hgs : mean (fun x => g x * g x) ≤ 4 := by
    apply le_trans _ (mean_const (α := V n) 4).le
    apply mean_le
    intro x
    have hx := (abs_sub _ _).trans (add_le_add (hf x) hfm)
    unfold g
    have t := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at t
    nlinarith
  have hp : 0 < (m : ℝ) := by positivity
  have he (R : Mat n k) :
      (mean (fun i : Fin m => f (mask R i)) - mean f)^2 =
        (∑ i : Fin m, ∑ j : Fin m, g (mask R i) * g (mask R j)) / (m : ℝ)^2 := by
    rw [← Finset.sum_mul_sum, ← sq, ← div_pow]
    simp only [g,mean,avg,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin,sub_div,mul_div_cancel_left₀ _ hp.ne']
  have hterm (i j : Fin m) : mean (fun R : Mat n k => g (mask R i) * g (mask R j))
      ≤ if i = j then 4 else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      exact (mask_mean i k (fun x => g x * g x)).trans_le hgs
    · rw [if_neg h, mask_pair_mean i j hm h g g, hg,zero_mul]
  simp_rw [he]
  have div_mean (f : Mat n k → ℝ) (r : ℝ) :
      mean (fun i => f i / r) = mean f / r := by
    simp only [mean,avg,← Finset.sum_div,div_right_comm _ r]
  rw [div_mean]
  simp_rw [mean_sum]
  calc
    _ ≤ (∑ i : Fin m, ∑ j : Fin m, if i = j then (4 : ℝ) else 0) / (m : ℝ)^2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hterm i j) (by positivity)
    _ = _ := by simp; field_simp
end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
set_option maxHeartbeats 800000
variable {n k m : ℕ}

-- A signed oracle can be measured using two deterministic queries with the same coins.
abbrev Oracle (n : ℕ) := V n → Bool → ℕ
def call (A : Adv) (a : ℕ) (v c : Bits) (y : V n) (b : Bool) : ℕ :=
  if A.run (encAdvice n a (v ++ b :: vec y ++ c)) = [true] then 1 else 0

def query (r : Guess k) (i : ℕ) : Bool := bit (r.2 + dot (coeff i) r.1)

def votes (m : ℕ) (f : Oracle n) (R : Mat n k) (r : Guess k) (j : Fin n) (b : Bool) :=
  ∑ i : Fin m, f (mask R i + unitV j) (query r i ^^ b)

def decode (m : ℕ) (f : Oracle n) (R : Mat n k) (r : Guess k) : Bits :=
  List.ofFn (fun j => decide (votes m f R r j false < votes m f R r j true))

noncomputable def score (f : Oracle n) (x y : V n) : ℝ :=
  (f y (bit (dot x y)) : ℝ) - f y (!bit (dot x y))

noncomputable def bias (f : Oracle n) (x : V n) : ℝ := mean (score f x)

def answer (x : V n) (R : Mat n k) (b : Bool) : Guess k :=
  (fun l => dot x (R.1 l), dot x R.2 + field b)

theorem query_answer (R : Mat n k) (x : V n) (i : ℕ) (b : Bool) :
    query (answer x R b) i = (bit (dot x (mask R i)) ^^ b) := by
  unfold query answer
  rw [dot_mask, add_right_comm, bit_add _ (field b),bit_field]

noncomputable def shifted (f : Oracle n) (x : V n) (j : Fin n) (y : V n) :=
  score f x (y + unitV j)

theorem estimate (R : Mat n k) (f : Oracle n) (x : V n) (j : Fin n) (b : Bool) (m : ℕ) :
    mean (fun i : Fin m => shifted f x j (mask R i)) =
      ((votes m f R (answer x R b) j (bit (x j) ^^ b) : ℝ) -
        votes m f R (answer x R b) j (!(bit (x j) ^^ b))) / m := by
  unfold mean avg votes
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_sum,← Finset.sum_sub_distrib]
  apply congrArg (· / (m : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  simp only [shifted,score,dot_add,dot_unit,bit_add,query_answer]
  cases bit (dot x (mask R i)) <;> cases bit (x j) <;> cases b <;> rfl

noncomputable def goodGuess (f : Oracle n) (x : V n) (R : Mat n k) : Guess k :=
  answer x R (decide (bias f x < 0))

noncomputable def error (f : Oracle n) (x : V n) (R : Mat n k) (m : ℕ) : ℝ :=
  ∑ j : Fin n, (mean (fun i : Fin m => shifted f x j (mask R i)) - bias f x)^2

theorem recovered (R : Mat n k) (f : Oracle n) (x : V n) (m : ℕ)
    (hm : 0 < m) (he : error f x R m < (bias f x)^2) :
    decode m f R (goodGuess f x R) = vec x := by
  apply congrArg List.ofFn
  funext j
  have hh := (Finset.single_le_sum (f := fun j : Fin n =>
    (mean (fun i : Fin m => shifted f x j (mask R i)) - bias f x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_lt he
  generalize hv : mean (fun i : Fin m => shifted f x j (mask R i)) = b at hh
  have hp : (0:ℝ) < m := by positivity
  unfold goodGuess
  by_cases h : bias f x < 0
  · have hb : b < 0 := by nlinarith
    rw [← hv, estimate R f x j true m, (div_lt_iff₀ hp), zero_mul, sub_neg, Nat.cast_lt] at hb
    rw [decide_eq_true h]
    cases hbit : bit (x j) <;> simp [hbit] at hb ⊢ <;> omega
  · have hb : 0 < b := by nlinarith
    rw [← hv, estimate R f x j false m, div_pos_iff_of_pos_right hp, sub_pos, Nat.cast_lt] at hb
    rw [decide_eq_false h]
    cases hbit : bit (x j) <;> simp [hbit] at hb ⊢ <;> omega

theorem error_bound (f : Oracle n) (x : V n) (hm : m ≤ 2^k) (hm0 : 0 < m)
    (hf : ∀ y b, f y b ≤ 1) :
    mean (fun R : Mat n k => error f x R m) ≤ (n : ℝ) * (4 / m) := by
  unfold error
  rw [mean_sum]
  nth_rw 1 [← show (∑ _ : Fin n, (4:ℝ) / m) = (n : ℝ) * (4 / m) by simp]
  apply Finset.sum_le_sum
  intro j _
  have he : mean (shifted f x j) = bias f x := mean_translate (score f x) (unitV j)
  rw [← he]
  apply mean_variance _ hm hm0
  intro y
  unfold shifted score
  have h1 (b) : (f (y + unitV j) b : ℝ) ≤ 1 := by exact_mod_cast hf _ b
  rw [abs_le]
  constructor <;> linarith [h1 (bit (dot x (y + unitV j))),h1 (!bit (dot x (y + unitV j))),
    Nat.cast_nonneg (α := ℝ) (f (y + unitV j) (bit (dot x (y + unitV j)))),
    Nat.cast_nonneg (α := ℝ) (f (y + unitV j) (!bit (dot x (y + unitV j))))]
end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
set_option maxHeartbeats 800000
variable {n k m : ℕ}

noncomputable def hit (m k : ℕ) (f : Oracle n) (x : V n) :=
  mean (fun R : Mat n k => mean (fun g : Guess k => if decode m f R g = vec x then (1:ℝ) else 0))

theorem card_guess (k : ℕ) : Fintype.card (Guess k) = 2^(k+1) := by
  simp [Guess,V,B,Fintype.card_prod,ZMod.card,pow_succ]

theorem bound (f : Oracle n) (x : V n) (hm : m ≤ 2^k) (hm0 : 0 < m)
    (hf : ∀ y b, f y b ≤ 1) (δ : ℝ) (hd : 0 < δ) (hmδ : (n : ℝ) * (4 / m) ≤ δ^3) :
    |bias f x| ≤ 2 * δ + (2:ℝ)^(k+1) * hit m k f x := by
  have hbf : |bias f x| ≤ 1 := by
    refine (mean_le_abs _).trans ((mean_le ?_).trans (mean_const 1).le)
    intro y
    have hc (b) : (f y b : ℝ) ≤ 1 := by exact_mod_cast hf _ _
    have hp (b) : 0 ≤ (f y b : ℝ) := Nat.cast_nonneg _
    unfold score
    rw [abs_le]
    constructor <;> linarith [hc (bit (dot x y)),hc (!bit (dot x y)),hp (bit (dot x y)),hp (!bit (dot x y))]
  let count (R : Mat n k) := ∑ g : Guess k, if decode m f R g = vec x then (1:ℝ) else 0
  have hR (R : Mat n k) : |bias f x| ≤ δ + error f x R m / δ^2 + count R := by
    have h1 : 0 ≤ count R := by unfold count; exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have h2 : 0 ≤ error f x R m := by unfold error; positivity
    by_cases e : error f x R m < (bias f x)^2
    · have h := Finset.single_le_sum (f := fun g : Guess k => if decode m f R g = vec x then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ (goodGuess f x R))
      rw [if_pos (recovered R f x m hm0 e)] at h
      change 1 ≤ count R at h
      linarith [div_nonneg h2 (sq_nonneg δ)]
    · by_cases hh : |bias f x| ≤ δ
      · linarith [div_nonneg h2 (sq_nonneg δ)]
      have hd2 := pow_le_pow_left₀ hd.le (le_of_not_ge hh) 2
      rw [sq_abs] at hd2
      have : 1 ≤ error f x R m / δ^2 :=
        (one_le_div (by positivity)).mpr (hd2.trans (le_of_not_gt e))
      linarith
  have he := (error_bound f x hm hm0 hf).trans hmδ
  have hd3 : mean (fun R : Mat n k => error f x R m) / δ^2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    exact he.trans (by ring_nf; exact le_rfl)
  have hH : (2:ℝ)^(k+1) * hit m k f x = mean count := by
    have h (R : Mat n k) : mean (fun g : Guess k => if decode m f R g = vec x then (1:ℝ) else 0) =
        count R / (2:ℝ)^(k+1) := by simp [count, mean, avg,pow_succ]
    unfold hit
    simp_rw [h]
    unfold mean avg
    rw [← Finset.sum_div]
    field_simp
  have h :=
    mean_le (α := Mat n k) (f := fun _ => |bias f x|) (g := fun R => δ + error f x R m / δ^2 + count R) hR
  rw [mean_const] at h
  have heq (g h : Mat n k → ℝ) :
      mean (fun R => g R + h R) = mean g + mean h := by
    simp [mean,avg, Finset.sum_add_distrib,add_div]
  have hdiv (g : Mat n k → ℝ) : mean (fun R => g R / δ^2) = mean g / δ^2 := by
    simp only [mean,avg,← Finset.sum_div,div_right_comm _ (δ^2)]
  rw [heq,heq,mean_const,hdiv] at h
  rw [hH]
  linarith

end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
set_option maxHeartbeats 800000
variable {n k m : ℕ}

noncomputable def point (A : Adv) (a : ℕ → ℕ) (n : ℕ) (x v : Bits) :=
  avg (cube n) (fun y => acceptProb A n a (v ++ ip x y :: y) -
    avg (Finset.univ : Finset Bool) (fun b => acceptProb A n a (v ++ b :: y)))

theorem point_eq (A : Adv) (a : ℕ → ℕ) (x : V n) (v : Bits) :
    2 * point A a n (vec x) v =
      avg (cube (A.coins n)) (fun c => bias (call A (a n) v c) x) := by
  have hcall (y : V n) (b : Bool) :
      acceptProb A n a (v ++ b :: vec y) =
        avg (cube (A.coins n)) (fun c => (call A (a n) v c y b : ℝ)) := by
    unfold acceptProb
    rw [uniformProb_eq_sum]
    simp [call,avg,encAdvice]
  have hscore (y : V n) :
      2 * (acceptProb A n a (v ++ ip (vec x) (vec y) :: vec y) -
        avg (Finset.univ : Finset Bool) (fun b => acceptProb A n a (v ++ b :: vec y))) =
      avg (cube (A.coins n)) (fun c => score (call A (a n) v c) x y) := by
    simp only [ip_vec,hcall,score,avg,Finset.sum_sub_distrib]
    rw [Fintype.sum_bool,Finset.card_univ,Fintype.card_bool]
    cases bit (dot x y) <;> simp only [Bool.not_true,Bool.not_false,Nat.cast_ofNat] <;> ring
  unfold point
  rw [cube_avg]
  unfold bias mean
  rw [avg_swap (cube (A.coins n)) _ (fun c y => score (call A (a n) v c) x y)]
  simp_rw [← hscore]
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

theorem point_avg {α : Type} [DecidableEq α] (A : Adv) (a : ℕ → ℕ) (S : Finset α)
    (x v : α → Bits) (n L : ℕ) (hmem : ∀ w ∈ S, x w ∈ cube n ∧ v w ∈ cube L) :
    advantage A n a (L + 1 + n)
      (lawOn (S ×ˢ cube n) (fun z => v z.1 ++ ip (x z.1) z.2 :: z.2))
      (lawOn ((S ×ˢ cube n) ×ˢ (Finset.univ : Finset Bool))
        (fun z => v z.1.1 ++ z.2 :: z.1.2)) =
      |avg S (fun w => point A a n (x w) (v w))| := by
  let D (z : α × Bits) := v z.1 ++ ip (x z.1) z.2 :: z.2
  let E (z : (α × Bits) × Bool) := v z.1.1 ++ z.2 :: z.1.2
  have hl (w) (hw : w ∈ S) (y) (hy : y ∈ cube n) (b : Bool) :
      v w ++ b :: y ∈ cube (L+1+n) := by
    rw [mem_cube_length,List.length_append,List.length_cons,
      (mem_cube_length _ _).mp (hmem w hw).2,(mem_cube_length _ _).mp hy]
    omega
  have hD (z) (hz : z ∈ S ×ˢ cube n) : D z ∈ cube (L+1+n) :=
    hl z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2 _
  have hE (z) (hz : z ∈ ((S ×ˢ cube n) ×ˢ (Finset.univ : Finset Bool))) :
      E z ∈ cube (L+1+n) := by
    have h := Finset.mem_product.mp (Finset.mem_product.mp hz).1
    exact hl _ h.1 _ h.2 _
  unfold advantage
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [sum_lawOn_mul _ _ D hD, sum_lawOn_mul _ _ E hE]
  change |avg (S ×ˢ cube n) (fun z => acceptProb A n a (D z)) -
      avg ((S ×ˢ cube n) ×ˢ (Finset.univ : Finset Bool)) (fun z => acceptProb A n a (E z))| = _
  rw [avg_product (S ×ˢ cube n),avg_product,avg_product]
  simp only [point, D, E, avg, Finset.sum_sub_distrib,sub_div]
end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
open Realizes
variable {n k m : ℕ}
set_option maxHeartbeats 700000

def matWord (R : Mat n k) : Bits :=
  join (fun l => vec (R.1 l)) ++ vec R.2
def guessWord (g : Guess k) : Bits := vec g.1 ++ [bit g.2]

@[simp] theorem matLen (R : Mat n k) : (matWord R).length = k*n+n := by
  rw [matWord,List.length_append,join_len _ (fun _ => vec_length _),vec_length]
@[simp] theorem guessLen (g : Guess k) : (guessWord g).length = k+1 := by
  simp [guessWord]

theorem matInj : Function.Injective (@matWord n k) := by
  intro R S h
  obtain ⟨h1,h2⟩ := List.append_inj h (by rw [join_len _ (fun _ => vec_length _),
    join_len _ (fun _ => vec_length _)])
  refine Prod.ext (funext fun i => vec_inj ?_) (vec_inj h2)
  rw [join_eq,join_eq] at h1
  simpa only [Blocks.block_flatten _ (fun _ => vec_length _)] using
    congrArg (fun w => Blocks.block n w i) h1
theorem guessInj : Function.Injective (@guessWord k) := by
  intro g h e
  obtain ⟨h1,h2⟩ := List.append_inj e (by simp)
  refine Prod.ext (vec_inj h1) ?_
  exact (Function.LeftInverse.injective field_bit) (List.cons.inj h2).1

theorem image_avg {α : Type} [Fintype α] (f : α → Bits) (n : ℕ)
    (hf : Function.Injective f) (hlen : ∀ x, (f x).length = n)
    (hcard : Fintype.card α = 2^n) (g : Bits → ℝ) :
    avg (cube n) g = mean (fun x => g (f x)) := by
  classical
  have himg : Finset.univ.image f = cube n := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr (fun x _ => mem_cube_iff_length.mpr (hlen x))
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ,hcard,cube_card]
  unfold mean avg
  rw [← himg,Finset.sum_image hf.injOn, Finset.card_image_of_injective _ hf]

theorem avg_append (m n : ℕ) (f : Bits → ℝ) :
    avg (cube (m+n)) f = avg (cube m) (fun x => avg (cube n) (fun y => f (x ++ y))) := by
  let g (z : Bits × Bits) := z.1 ++ z.2
  let S := cube m ×ˢ cube n
  have hi : Set.InjOn g ↑S := by
    intro p hp q hq he
    have h := (mem_cube_iff_length.mp (Finset.mem_product.mp hp).1).trans
      (mem_cube_iff_length.mp (Finset.mem_product.mp hq).1).symm
    exact Prod.ext (List.append_inj he h).1 (List.append_inj he h).2
  have he : S.image g = cube (m+n) := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.image_subset_iff.mpr (fun z hz => mem_cube_iff_length.mpr ?_)
      simp [g,mem_cube_iff_length.mp (Finset.mem_product.mp hz).1,
        mem_cube_iff_length.mp (Finset.mem_product.mp hz).2]
    rw [Finset.card_image_iff.mpr hi,show S = cube m ×ˢ cube n from rfl,Finset.card_product]
    simp [cube_card,pow_add]
  rw [← avg_product (cube m) (cube n) (fun p => f (g p))]
  unfold avg
  rw [← he,Finset.sum_image hi,Finset.card_image_iff.mpr hi]

theorem matAvg (n k : ℕ) (f : Bits → ℝ) :
    avg (cube (k*n+n)) f = mean (fun R : Mat n k => f (matWord R)) :=
  image_avg _ _ matInj matLen (by
    simp [Mat,V,B,pow_add,← pow_mul,Nat.mul_comm]) f
theorem guessAvg (k : ℕ) (f : Bits → ℝ) :
    avg (cube (k+1)) f = mean (fun g : Guess k => f (guessWord g)) :=
  image_avg _ _ guessInj guessLen (card_guess k) f

end HILL.PRG.AuxGL

namespace HILL.PRG.Realizes
open AuxGL UnpairMachine WordCodecs
set_option maxHeartbeats 800000
variable {α : Type} {i : α → Bits} {n m k : α → ℕ}

theorem N.unpair (hm : N i m) :
    N i (fun a => (Nat.unpair (m a)).1) ∧ N i (fun a => (Nat.unpair (m a)).2) := by
  have h := (hm.word.run decodeWord_polytime).congr
    (y := fun a => encAdvice (Nat.unpair (m a)).1 (Nat.unpair (m a)).2 [])
    (by intro a; rw [decodeWord_eq,List.length_replicate])
  exact ⟨h.first,h.rest.first⟩

theorem N.unpairPair (hm : N i (fun a => Nat.pair (m a) (n a))) : N i m ∧ N i n :=
  ⟨hm.unpair.1.congr (by simp),hm.unpair.2.congr (by simp)⟩

theorem Test.bool {P : α → Prop} [DecidablePred P] (hp : Test i P) :
    R i (fun a => [decide (P a)]) := by
  refine (R.ite hp (R.const i [true]) (R.const i [false])).congr ?_
  intro a
  split_ifs <;> simp_all

theorem N.count (hn : N i n) (m : α → ℕ) (hle : ∀ a, m a ≤ n a)
    (h : Test (rowIn i n) (fun p => p.2.val < m p.1)) : N i m := by
  refine (N.sum (f := fun a j => if j.val < m a then 1 else 0) hn (h.num.congr (by intro p; simp))).congr ?_
  intro a
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  symm
  conv_lhs => rw [← Fintype.card_fin (m a)]
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun j _ => ⟨j.val, j.isLt.trans_le (hle a)⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
  · intro j _ l _ h
    exact Fin.ext (congrArg (fun t : Fin (n a) => t.val) h)
  · intro j hj
    exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩

theorem N.div (hn : N i n) (hm : N i m) (hp : ∀ a, 0 < m a) :
    N i (fun a => n a / m a) := by
  apply hn.count _ (fun _ => Nat.div_le_self _ _)
  have h := ((N.index i n).add (N.const _ 1)).mul (hm.lift n)
  exact (h.le (hn.lift n)).congr (fun p => (Nat.le_div_iff_mul_le (hp _)).symm)

theorem N.pow2 (hn : N i n) (hm : N i m) (hp : ∀ a, 2^m a ≤ n a) :
    N i (fun a => 2 ^ m a) := by
  apply hn.count _ hp
  exact (((N.index i n).add (N.const _ 1)).clog.le (hm.lift n)).congr
    (fun p => Nat.clog_le_iff_le_pow (by decide))

theorem N.test (hn : N i n) (hm : N i m) (hk : N i k) (hp : ∀ a, 2^k a ≤ m a) :
    R i (fun a => [(n a).testBit (k a)]) := by
  have h := hn.div (hm.pow2 hk hp) (fun _ => by positivity)
  refine (((N.const i 2).dvd h).not.bool).congr ?_
  intro a
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.dvd_iff_mod_eq_zero,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem R.xor {f g : α → Bool} (hf : R i (fun a => [f a])) (hg : R i (fun a => [g a])) :
    R i (fun a => [f a ^^ g a]) := by
  have ho := (hg.wordTest [true]).not.bool
  refine (R.ite (hf.wordTest [true]) ho hg).congr ?_
  intro a
  cases f a <;> cases g a <;> simp

end HILL.PRG.Realizes

namespace HILL.PRG.AuxGL
open Realizes
set_option maxHeartbeats 900000
variable {α : Type} {i v c : α → Bits} {n m k a t : α → ℕ}

theorem r_dot {f g : (p : α) → V (k p)}
    (hk : N i k) (hf : R i (fun p => vec (f p))) (hg : R i (fun p => vec (g p))) :
    R i (fun p => [bit (dot (f p) (g p))]) :=
  (R.ip hk hf hg).congr (fun _ => congrArg (fun b => [b]) (ip_vec _ _))

theorem r_entry {f : (p : α) → V (k p)} {j : (p : α) → Fin (k p)}
    (hf : R i (fun p => vec (f p))) (hj : N i (fun p => (j p).val)) :
    R i (fun p => [bit (f p (j p))]) :=
  (hf.bit hj (fun p => by rw [vec_length]; exact (j p).isLt)).congr (by intro p; simp [vec])

theorem r_coeff (ht : N i t) (hk : N i k) (hm : N i m) (he : ∀ p, k p = Nat.clog 2 (m p)) :
    R i (fun p => vec (coeff (k := k p) (t p))) := by
  apply R.ofFn hk
  have h := (ht.lift k).test (hm.lift k) (N.index i k)
    (fun p => Nat.le_of_lt (Nat.pow_lt_of_lt_clog (show p.2.val < Nat.clog 2 (m p.1)
      from p.2.isLt.trans_eq (he p.1))))
  exact h.congr (by intro p; simp [coeff,bit_field])

theorem r_mask {F : (p : α) → Mat (n p) (k p)}
    (hn : N i n) (hk : N i k) (hr : R i (fun p => matWord (F p)))
    (hc : R i (fun p => vec (coeff (k := k p) (t p)))) :
    R i (fun p => vec (mask (F p) (t p))) := by
  obtain ⟨hmat,hvec⟩ := hr.split (hk.mul hn) (fun p => join_len _ (fun _ => vec_length _))
  have column : R (rowIn i n) (fun p => vec (n := k p.1)
      (fun l => (F p.1).1 l p.2)) := by
    let kk := fun p : Row n => k p.1
    apply R.ofFn (hk.lift n)
    have h := (hmat.lift n).chunk (hn.lift n) (fun p l => vec_length _)
    exact r_entry (j := fun p : Row kk => p.1.2) h ((N.index i n).lift kk)
  apply R.ofFn hn
  have h := r_dot (hk.lift n) (hc.lift n) column
  exact (hvec.ofFnBit.xor h).congr (by intro p; simp [mask,bit_add])

theorem r_query {g : (p : α) → Guess (k p)}
    (hk : N i k) (hg : R i (fun p => guessWord (g p)))
    (hc : R i (fun p => vec (coeff (k := k p) (t p)))) :
    R i (fun p => [query (g p) (t p)]) := by
  obtain ⟨hv,hb⟩ := hg.split hk (fun p => vec_length _)
  exact (hb.xor (r_dot hk hc hv)).congr (by intro p; simp [query, bit_add])

theorem r_shift {y : (p : α) → V (n p)} {j : (p : α) → Fin (n p)}
    (hn : N i n) (hy : R i (fun p => vec (y p))) (hj : N i (fun p => (j p).val)) :
    R i (fun p => vec (y p + unitV (j p))) := by
  apply R.ofFn hn
  refine (hy.ofFnBit.xor ((N.index i n).eq (hj.lift n)).bool).congr ?_
  intro p
  simp only [Pi.add_apply,bit_add,unitV,Fin.val_inj]
  by_cases h : p.2 = j p.1
  · simp [h,show bit 1 = true from rfl,show bit 0 = false from rfl]
  · simp [h,show bit 1 = true from rfl,show bit 0 = false from rfl]

theorem r_votes (A : Adv) (b : Bool)
    {F : (p : α) → Mat (n p) (k p)} {g : (p : α) → Guess (k p)}
    {j : (p : α) → Fin (n p)}
    (hn : N i n) (ha : N i a) (hk : N i k) (hm : N i m) (he : ∀ p, k p = Nat.clog 2 (m p))
    (hv : R i v) (hc : R i c) (hr : R i (fun p => matWord (F p)))
    (hg : R i (fun p => guessWord (g p))) (hj : N i (fun p => (j p).val)) :
    N i (fun p => votes (m p) (call A (a p) (v p) (c p)) (F p) (g p) (j p) b) := by
  apply N.sum hm
  have hcoef := r_coeff (N.index i m) (hk.lift m) (hm.lift m) (fun p => he p.1)
  have hq := r_query (hk.lift m) (hg.lift m) hcoef
  have hy := r_mask (hn.lift m) (hk.lift m) (hr.lift m) hcoef
  have hz := r_shift (j := fun p : Row m => j p.1) (hn.lift m) hy (hj.lift m)
  have hb := hq.xor (R.const _ [b])
  have h := (hn.lift m).encA (ha.lift m)
    (((hv.lift m).append (hb.append hz)).append (hc.lift m))
  exact ((h.run A.polyTime).wordTest [true]).num.congr (by intro p; simp [call])

theorem r_decode (A : Adv)
    {F : (p : α) → Mat (n p) (k p)} {g : (p : α) → Guess (k p)}
    (hn : N i n) (ha : N i a) (hk : N i k) (hm : N i m) (he : ∀ p, k p = Nat.clog 2 (m p))
    (hv : R i v) (hc : R i c) (hr : R i (fun p => matWord (F p)))
    (hg : R i (fun p => guessWord (g p))) :
    R i (fun p => decode (m p) (call A (a p) (v p) (c p)) (F p) (g p)) := by
  apply R.ofFn hn
  have hs (b : Bool) := r_votes A b (j := fun p : Row n => p.2)
    (hn.lift n) (ha.lift n) (hk.lift n) (hm.lift n) (fun p => he p.1)
    (hv.lift n) (hc.lift n) (hr.lift n) (hg.lift n) (N.index i n)
  exact (((hs true).le (hs false)).not.congr (fun _ => not_le)).bool
end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
open Realizes
set_option maxHeartbeats 700000

def samples (d n : ℕ) := 4*n^(3*d+1)
def width (d n : ℕ) := Nat.clog 2 (samples d n)
def total (n m k L a c : ℕ) :=
  Nat.pair (Nat.pair L a) (Nat.pair c (Nat.pair m (k*n+n+(k+1))))
def spare (n m k L a c : ℕ) :=
  total n m k L a c - (L + (c + (k*n+n + (k+1))))
def budget (n m k L a c : ℕ) :=
  c + ((k*n+n) + ((k+1) + spare n m k L a c))

theorem total_spec (n m k L a c : ℕ) :
    L + budget n m k L a c = total n m k L a c := by
  have h := Nat.add_le_pair (Nat.pair L a) (Nat.pair c (Nat.pair m (k*n+n+(k+1))))
  have h1 := Nat.add_le_pair c (Nat.pair m (k*n+n+(k+1)))
  have h2 := Nat.left_le_pair L a
  have h3 := Nat.right_le_pair m (k*n+n+(k+1))
  unfold budget spare total
  omega

theorem poly_add {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n + q n) :=
  isPoly_of_le (fun _ => Nat.add_le_pair _ _) (isPoly_pair hp hq)
theorem poly_mul {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n * q n) := by
  apply isPoly_of_le _ (isPoly_pair hp hq)
  intro n
  have h := Nat.max_sq_add_min_le_pair (p n) (q n)
  exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
    (by rw [← sq]; omega)
theorem poly_const (c : ℕ) : IsPoly (fun _ => c) := ⟨c, fun _ => Nat.le_add_left _ _⟩
theorem poly_id : IsPoly id := ⟨1,by simp⟩
theorem poly_pow (d : ℕ) : IsPoly (fun n => n ^ d) := by
  induction d with
  | zero => simpa using poly_const 1
  | succ d ih => simpa only [pow_succ,id_eq] using poly_mul ih poly_id

theorem poly_budget (d : ℕ) (L a c : ℕ → ℕ) (hL : IsPoly L) (ha : IsPoly a) (hc : IsPoly c) :
    IsPoly (fun n => budget n (samples d n) (width d n) (L n) (a n) (c n)) := by
  have hm : IsPoly (samples d) := poly_mul (poly_const 4) (poly_pow _)
  have hk : IsPoly (width d) :=
    isPoly_of_le (fun n => Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)) hm
  refine isPoly_of_le ?_ (isPoly_pair (isPoly_pair hL ha) (isPoly_pair hc (isPoly_pair hm
    (poly_add (poly_add (poly_mul hk poly_id) poly_id) (poly_add hk (poly_const 1))))))
  exact fun n => (Nat.le_add_left _ _).trans (total_spec ..).le

structure Input (A : Adv) (L a : ℕ → ℕ) (d : ℕ) where
  n : ℕ
  v : Bits
  hv : v ∈ cube (L n)
  c : Bits
  hc : c ∈ cube (A.coins n)
  mat : Mat n (width d n)
  g : Guess (width d n)
  pad : Bits
  hp : pad ∈ cube (spare n (samples d n) (width d n) (L n) (a n) (A.coins n))

variable {A : Adv} {L a : ℕ → ℕ} {d : ℕ}
def Input.word (p : Input A L a d) :=
  enc p.n (p.v ++ (p.c ++ (matWord p.mat ++ (guessWord p.g ++ p.pad))))
def Input.target (p : Input A L a d) :=
  decode (samples d p.n) (call A (a p.n) p.v p.c) p.mat p.g

theorem machine (A : Adv) (L a : ℕ → ℕ) (d : ℕ) :
    R (α := Input A L a d) Input.word Input.target := by
  let i := @Input.word A L a d
  have h := R.input i
  have hn : N i (fun p => p.n) := h.first
  have hr := h.rest
  have ht : N i (fun p => total p.n (samples d p.n) (width d p.n)
      (L p.n) (a p.n) (A.coins p.n)) := by
    refine hr.len.congr ?_
    intro p
    rw [List.length_append,List.length_append,List.length_append,List.length_append,
      matLen,guessLen,mem_cube_iff_length.mp p.hv,mem_cube_iff_length.mp p.hc,
      mem_cube_iff_length.mp p.hp]
    exact total_spec ..
  unfold total at ht
  obtain ⟨hl,ha⟩ := ht.unpairPair.1.unpairPair
  obtain ⟨hc,hrest⟩ := ht.unpairPair.2.unpairPair
  have hm := hrest.unpairPair.1
  have hk := hm.clog
  obtain ⟨hv,h1⟩ := hr.split hl (fun p => mem_cube_iff_length.mp p.hv)
  obtain ⟨hw,h2⟩ := h1.split hc (fun p => mem_cube_iff_length.mp p.hc)
  obtain ⟨hmat,h3⟩ := h2.split ((hk.mul hn).add hn) (fun p => matLen _)
  have hg := (h3.split (hk.add (N.const i 1)) (fun p => guessLen _)).1
  exact r_decode A hn ha hk hm (fun _ => rfl) hv hw hmat hg

end HILL.PRG.AuxGL

namespace HILL.PRG.AuxGL
open Realizes
set_option maxHeartbeats 900000

theorem recovery (A : Adv) (L a : ℕ → ℕ) (d : ℕ) (hl : IsPoly L) (ha : IsPoly a) :
    ∃ D : Adv, ∀ n : ℕ, ∀ v ∈ cube (L n), ∀ x : V n,
      uniformProb (cube (D.coins n)) (fun r => D.run (enc n (v ++ r)) = vec x) =
        avg (cube (A.coins n)) (fun c =>
          hit (samples d n) (width d n) (call A (a n) v c) x) := by
  obtain ⟨M,hM,he⟩ := machine A L a d
  let D : Adv := ⟨M,hM,_,poly_budget d L a A.coins hl ha A.coinsPoly⟩
  refine ⟨D,fun n v hv x => ?_⟩
  let k := width d n
  let m := samples d n
  let s := spare n m k (L n) (a n) (A.coins n)
  rw [uniformProb_eq_sum]
  change avg (cube (A.coins n + ((k*n+n) + ((k+1)+s))))
    (fun r => if M (enc n (v ++ r)) = vec x then (1:ℝ) else 0) = _
  rw [avg_append]
  apply avg_congr
  intro c hc
  rw [avg_append,matAvg]
  apply avg_congr
  intro R _
  rw [avg_append,guessAvg]
  apply avg_congr
  intro g _
  refine (avg_congr _ ?_).trans (avg_const _ (cube_nonempty s) _)
  intro r hr
  have e := he ⟨n,v,hv,c,hc,R,g,r,hr⟩
  change M (enc n (v ++ (c ++ (matWord R ++ (guessWord g ++ r))))) =
    decode m (call A (a n) v c) R g at e
  simp only [e,m]

theorem samples_pos (d n : ℕ) (hn : 0 < n) : 0 < samples d n := by
  unfold samples; positivity
theorem width_bound (d n : ℕ) (hn : 0 < n) : 2^(width d n+1) ≤ 4*samples d n := by
  have h : 1 < samples d n := by
    have hp : 0 < n^(3*d+1) := by positivity
    unfold samples
    omega
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  have he : 2^width d n ≤ 2^((Nat.clog 2 (samples d n)).pred+1) :=
    Nat.pow_le_pow_right (by decide) (by unfold width; rw [Nat.pred_eq_sub_one]; omega)
  rw [pow_succ] at he
  rw [pow_succ]
  omega

theorem samples_bound (d n : ℕ) (hn : 0 < n) :
    (n:ℝ) * (4 / samples d n) ≤ (1/(n:ℝ)^d)^3 := by
  unfold samples
  push_cast
  rw [pow_succ, Nat.mul_comm 3 d,pow_mul]
  field_simp
  exact le_rfl

theorem avg_abs {α : Type} (s : Finset α) (f : α → ℝ) :
    |avg s f| ≤ avg s (fun i => |f i|) := by
  unfold avg
  rw [abs_div,abs_of_nonneg (a := (s.card:ℝ)) (by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)

theorem avg_bound {α : Type} (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ)
    (b c : ℝ) (h : ∀ x ∈ s, 2 * |f x| ≤ b + c * g x) :
    2 * |avg s f| ≤ b + c * avg s g := by
  refine (mul_le_mul_of_nonneg_left (avg_abs s f) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hh : avg s (fun x => 2 * |f x|) ≤ avg s (fun x => b + c * g x) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)
  have hh' : 2 * avg s (fun x => |f x|) ≤ avg s (fun _ => b) + c * avg s g := by
    simpa only [avg, Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc] using hh
  rwa [avg_const s hs b] at hh'

theorem point_bound (A : Adv) (a : ℕ → ℕ) (d n : ℕ) (hn : 0 < n) (x : V n) (v : Bits) :
    2 * |point A a n (vec x) v| ≤ 2 * (1/(n:ℝ)^d) +
      (2:ℝ)^(width d n+1) * avg (cube (A.coins n))
        (fun c => hit (samples d n) (width d n) (call A (a n) v c) x) := by
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,point_eq,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let C := cube (A.coins n)
  let b := fun c => bias (call A (a n) v c) x
  let g := fun c => hit (samples d n) (width d n) (call A (a n) v c) x
  have hh (c : Bits) : 2 * |b c| ≤ 2 * (2 * (1/(n:ℝ)^d)) + (2 * 2^(width d n+1)) * g c := by
    have hf : ∀ y : V n, ∀ z, call A (a n) v c y z ≤ 1 := by
      intro y z; unfold call; split <;> omega
    have h := bound (call A (a n) v c) x (Nat.le_pow_clog (by decide : 1 < 2) (samples d n))
      (samples_pos d n hn) hf _ (by positivity) (samples_bound d n hn)
    change |b c| ≤ _ + (2:ℝ)^(width d n+1) * g c at h
    linarith
  have hg := avg_bound C (cube_nonempty _) b g _ _ (fun c _ => hh c)
  change |avg C b| ≤ 2 * (1/(n:ℝ)^d) + (2:ℝ)^(width d n+1) * avg C g
  linarith

end HILL.PRG.AuxGL

open HILL.PRG HILL.PRG.AuxGL

set_option maxHeartbeats 1000000
theorem solution
    {Ω : ℕ → Type} [∀ n, DecidableEq (Ω n)]
    (S : ∀ n, Finset (Ω n)) (x v : ∀ n, Ω n → Bits)
    (L : ℕ → ℕ) (hL : IsPoly L)
    (hS : ∀ n, 1 ≤ n → (S n).Nonempty)
    (hmem : ∀ n, 1 ≤ n → ∀ w ∈ S n, x n w ∈ cube n ∧ v n w ∈ cube (L n))
    (hard : ∀ B : Adv, Negligible (fun n =>
      uniformProb (S n ×ˢ cube (B.coins n))
        (fun z => B.run (enc n (v n z.1 ++ z.2)) = x n z.1)))
    (a : ℕ → ℕ) (ha : IsPoly a) :
    CompIndist a (fun n => L n + 1 + n)
      (fun n => lawOn (S n ×ˢ cube n)
        (fun z => v n z.1 ++ ip (x n z.1) z.2 :: z.2))
      (fun n => lawOn ((S n ×ˢ cube n) ×ˢ (Finset.univ : Finset Bool))
        (fun z => v n z.1.1 ++ z.2 :: z.1.2)) := by
  intro A e
  let d := e+1
  obtain ⟨D,hD⟩ := recovery A L a d hL ha
  obtain ⟨T,hT⟩ := hard D (3*d+1+d)
  refine ⟨max T 10,fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := hn1
  have hn10 : (10:ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
  let success := fun w => uniformProb (cube (D.coins n))
      (fun r => D.run (enc n (v n w ++ r)) = x n w)
  have hsucc : avg (S n) success < 1 / (n:ℝ)^(3*d+1+d) := by
    have hp := hT n (by omega)
    dsimp only at hp
    rw [uniformProb_product_average (S n) (cube (D.coins n))
      (fun w r => D.run (enc n (v n w ++ r)) = x n w)] at hp
    exact hp
  let p := fun w => point A a n (x n w) (v n w)
  have h (w) (hw : w ∈ S n) : 2 * |p w| ≤ 2 * (1/(n:ℝ)^d) +
      (2:ℝ)^(width d n+1) * success w := by
    obtain ⟨hx,hv⟩ := hmem n hn1 w hw
    rw [cube_vec] at hx
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hx
    unfold p success
    rw [← hu,hD n _ hv u]
    exact point_bound A a d n hn0 _ _
  dsimp only
  rw [point_avg A a (S n) (x n) (v n) n (L n) (hmem n hn1)]
  have hm : (2:ℝ)^(width d n+1) ≤ 16 * (n:ℝ)^(3*d+1) := by
    have hh := width_bound d n hn0
    unfold samples at hh
    rw [← mul_assoc] at hh
    exact_mod_cast hh
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply lt_of_le_of_lt (avg_bound (S n) (hS n hn1) p success _ _ h)
  calc
    _ < 2 * (1/(n:ℝ)^d) + 16 * (n:ℝ)^(3*d+1) * (1/(n:ℝ)^(3*d+1+d)) :=
      add_lt_add_right (lt_of_lt_of_le (mul_lt_mul_of_pos_left hsucc (by positivity))
        (mul_le_mul_of_nonneg_right hm (by positivity))) _
    _ = 18 / (n:ℝ)^d := by
      rw [pow_add _ (3*d+1)]
      field_simp
      ring
    _ ≤ 2 * (1/(n:ℝ)^e) := by
      unfold d
      rw [pow_succ]
      field_simp
      linarith
