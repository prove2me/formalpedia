-- Prove2me | solution 1 for HILL.PRG.false_entropy64_to_gen
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:31:10.021831+00:00
-- url     : https://prove2.me/submissions/f0bf2d1b-ca37-4981-bbb5-825a1a37fb28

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
namespace HILL.PRG.Realizes

open WordCodecs
open scoped Classical
set_option maxHeartbeats 1500000

variable {α : Type} {i x y : α → Bits} {n d : α → ℕ}

theorem N.param {t : ℕ → ℕ} (hn : N i n) (ht : PTimeParam t) : N i (fun a => t (n a)) :=
  (hn.word.run ht.2).congr (by simp)

theorem N.keyLen {h : HashFamily} (hn : N i n) (hh : h.PTime)
    (hd : N i (fun a => h.outLen (n a))) : N i (fun a => h.keyLen (n a)) := by
  obtain ⟨K,I,hK,hI,hki⟩ := hh.2.2.2.1
  exact ((hn.encA hd (R.const i [])).run hK).congr (fun a => (hki _).1)
theorem index_len {m : ℕ} (j : Fin m) : (indexBits j).length = m := by
  simp only [indexBits, List.length_append, List.length_replicate, List.length_singleton]
  omega
end HILL.PRG.Realizes
/- The following code uses a dyadic reindexing of the security parameter.
The resulting exact binary coding of all the factors preserves the finite laws.
Selected finite-set reindexing lemmas, random-tape identities and polynomial bounds
adapt the proof of Lemma 4.16 credited above. -/


namespace HILL.PRG.Realizes
open scoped Classical
set_option maxHeartbeats 1500000

variable {α : Type} {i : α → Bits} {m n k d : α → ℕ}

theorem N.select {P : (a : α) → Fin (k a) → Prop} (hk : N i k)
    (hp : Test (rowIn i k) (fun a => P a.1 a.2))
    (hb : ∀ a, n a < k a) (he : ∀ a j, P a j ↔ j.val = n a) :
    N i n := by
  have hs := N.sum (f := fun a j => j.val * if P a j then 1 else 0) hk
    ((N.index i k).mul hp.num)
  refine hs.congr ?_
  intro a
  let b : Fin (k a) := ⟨n a, hb a⟩
  have he' (j : Fin (k a)) : P a j ↔ j = b := (he a j).trans (show j.val = b.val ↔ j = b from Fin.ext_iff.symm)
  simp [he',b]

theorem N.div (hm : N i m) (hn : N i n) (h : ∀ a, 0 < n a) :
    N i (fun a => m a / n a) := by
  let K := fun a => m a + 1
  have hj := N.index i K
  have ht := ((hj.mul (hn.lift K)).le (hm.lift K)).and
    ((((hj.add (N.const _ 1)).mul (hn.lift K)).le (hm.lift K)).not)
  refine N.select (P := fun a j =>
    j.val * n a ≤ m a ∧ ¬ (j.val + 1) * n a ≤ m a)
    (hm.add (N.const _ 1)) ht (fun a => Nat.lt_succ_of_le (Nat.div_le_self ..)) ?_
  intro a j
  constructor
  · exact fun he => (Nat.div_eq_of_lt_le he.1 (lt_of_not_ge he.2)).symm
  · intro he
    rw [he,Nat.succ_mul]
    exact ⟨Nat.div_mul_le_self .., not_le.mpr (Nat.lt_div_mul_add (h _))⟩

theorem N.mod (hm : N i m) (hn : N i n) (h : ∀ a, 0 < n a) :
    N i (fun a => m a % n a) :=
  (hm.sub (hn.mul (hm.div hn h))).congr (fun _ => (Nat.mod_eq_sub_mul_div ..).symm)

theorem N.powBound (hm : N i m) (hk : N i k) (hb : ∀ a, 2^(m a) ≤ k a) :
    N i (fun a => 2^(m a)) := by
  let K := fun a => k a + 1
  have hj := N.index i K
  refine N.select (P := fun a j =>
    (∃ z : ℕ, j.val = 2^z) ∧ Nat.clog 2 j.val = m a)
    (hk.add (N.const _ 1)) (hj.powTwo.and (hj.clog.eq (hm.lift K)))
    (fun a => Nat.lt_succ_of_le (hb a)) ?_
  intro a j
  constructor
  · rintro ⟨⟨z,hz⟩,he⟩
    rw [hz, Nat.clog_pow _ _ (by decide)] at he
    rw [hz,he]
  · intro he
    exact ⟨⟨_,he⟩,by rw [he,Nat.clog_pow _ _ (by decide)]⟩

def width (n : ℕ) := Nat.clog 2 (n+1)
def scale (n : ℕ) := 2 ^ width n

theorem scale_ge (n : ℕ) : n + 1 ≤ scale n := Nat.le_pow_clog (by decide) _
theorem scale_le (n : ℕ) : scale n ≤ 2 * (n+1) := by
  unfold scale
  cases he : width n with
  | zero => simp; omega
  | succ t =>
    have h := Nat.pow_lt_of_lt_clog (show t < Nat.clog 2 (n+1) by change t < width n; omega)
    rw [pow_succ]
    omega

theorem N.scale (hn : N i n) : N i (fun a => Realizes.scale (n a)) :=
  ((hn.add (N.const i 1)).clog).powBound ((N.const i 2).mul (hn.add (N.const i 1)))
    (fun _ => scale_le _)

def compact {p : ℕ} (c : ℕ) (j : Fin p) : Bits :=
  List.ofFn (fun b : Fin c => j.val.testBit b.val)

theorem compact_len {p c : ℕ} (j : Fin p) : (compact c j).length = c := List.length_ofFn

theorem compact_inj {p c : ℕ} (he : p = 2 ^ c) :
    Function.Injective (@compact p c) := by
  intro j l h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < c
  · exact congrFun (List.ofFn_injective h) ⟨t,ht⟩
  · have hp : p ≤ 2^t := he.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (j.isLt.trans_le hp),
      Nat.testBit_lt_two_pow (l.isLt.trans_le hp)]

theorem Test.lift {P : α → Prop} (hp : Test i P) (k : α → ℕ) :
    Test (rowIn i k) (fun a => P a.1) := hp.num.lift k

theorem Test.all {P : (a : α) → Fin (k a) → Prop} (hk : N i k)
    (hp : Test (rowIn i k) (fun a => P a.1 a.2)) : Test i (fun a => ∀ j, P a j) :=
  (Test.ex (p := fun a j => ¬ P a j) hk hp.not).not.congr (by simp)

theorem Test.singleton {b : α → Bool} (hb : R i (fun a => [b a])) :
    Test i (fun a => b a = true) := (hb.wordTest [true]).congr (by simp)

theorem R.decode {j : (a : α) → Fin (m a)} (hm : N i m) (hd : N i d)
    (he : ∀ a, m a = 2 ^ d a)
    (hr : R i (fun a => compact (d a) (j a))) :
    R i (fun a => indexBits (j a)) := by
  let P (a : α) (l : Fin (m a)) :=
    ∀ b : Fin (d a), l.val.testBit b.val = (j a).val.testBit b.val
  have hp : Test (rowIn i m) (fun a => P a.1 a.2) := by
    let d' : Row m → ℕ := fun a => d a.1
    have hj := (N.index i m).lift d'
    have hg := ((hr.lift m).ofFnBit)
    have hb := (N.index (rowIn i m) d').powBound ((hm.lift m).lift d') (fun a => by
      change 2 ^ a.2.val ≤ m a.1.1
      rw [he]
      exact Nat.pow_le_pow_right (by decide) a.2.isLt.le)
    have hc := ((hj.div hb (fun _ => by positivity)).mod (N.const _ 2)
      (fun _ => by decide)).eq (N.const _ 1)
    refine Test.all (P := fun a b => a.2.val.testBit b.val = (j a.1).val.testBit b.val)
      (hd.lift m) ((hc.num.eq (Test.singleton hg).num).congr ?_)
    intro a
    rw [Nat.testBit_eq_decide_div_mod_eq (x := a.1.2.val)]
    split_ifs <;> simp_all
  have hl : N i (fun a => (j a).val) := by
    refine N.select (P := P) hm hp (fun a => (j a).isLt) ?_
    intro a l
    exact ⟨fun h => congrArg Fin.val (compact_inj (he a) (congrArg List.ofFn (funext h))),
      fun h b => congrArg (fun t : ℕ => t.testBit b.val) h⟩
  exact (hl.word.append (R.const i [false])).append
    (((hm.sub hl).sub (N.const i 1)).repeatFalse)

end HILL.PRG.Realizes


namespace HILL.PRG.Realizes
open scoped Classical
set_option maxHeartbeats 1800000

variable {n p c k r u z t : ℕ}

theorem join_inj {q : ℕ} {f g : Fin k → Bits}
    (hf : ∀ i, (f i).length = q) (hg : ∀ i, (g i).length = q)
    (h : join f = join g) : f = g := by
  rw [join_eq,join_eq] at h
  funext i
  rw [← Blocks.block_flatten f hf i, ← Blocks.block_flatten g hg i, h]

def packed (c : ℕ) (s : Seed64 p k r u) : Bits :=
  join (fun j => List.ofFn (s.X j)) ++
  join (fun j => compact c (s.I j)) ++
  join (fun j => List.ofFn (s.R j)) ++ List.ofFn s.U ++
  join (fun j => List.ofFn (s.Y j))

def plen (p k r u c : ℕ) := k*p + k*c + k*r + u + k*p

theorem packed_len (c : ℕ) (s : Seed64 p k r u) : (packed c s).length = plen p k r u c := by
  unfold packed plen
  rw [List.length_append,List.length_append,List.length_append,List.length_append,
    join_len _ (fun _ => List.length_ofFn),join_len _ (fun _ => compact_len _),
    join_len _ (fun _ => List.length_ofFn),List.length_ofFn,join_len _ (fun _ => List.length_ofFn)]

theorem packed_inj (hp : p = 2^c) : Function.Injective (@packed p k r u c) := by
  rintro ⟨X,I,K,U,Y⟩ ⟨X',I',K',U',Y'⟩ h
  simp only [packed,List.append_assoc] at h
  obtain ⟨x,h⟩ := List.append_inj h (by rw [join_len _ (fun _ => List.length_ofFn),
    join_len _ (fun _ => List.length_ofFn)])
  obtain ⟨i,h⟩ := List.append_inj h (by rw [join_len _ (fun _ => compact_len _),
    join_len _ (fun _ => compact_len _)])
  obtain ⟨a,h⟩ := List.append_inj h (by rw [join_len _ (fun _ => List.length_ofFn),
    join_len _ (fun _ => List.length_ofFn)])
  obtain ⟨b,y⟩ := List.append_inj h (by simp)
  have hX : X = X' := funext fun j => List.ofFn_injective
    (congrFun (join_inj (fun _ => List.length_ofFn) (fun _ => List.length_ofFn) x) j)
  have hI : I = I' := funext fun j => compact_inj hp
    (congrFun (join_inj (fun _ => compact_len _) (fun _ => compact_len _) i) j)
  have hK : K = K' := funext fun j => List.ofFn_injective
    (congrFun (join_inj (fun _ => List.length_ofFn) (fun _ => List.length_ofFn) a) j)
  have hU := List.ofFn_injective b
  have hY : Y = Y' := funext fun j => List.ofFn_injective
    (congrFun (join_inj (fun _ => List.length_ofFn) (fun _ => List.length_ofFn) y) j)
  rw [hX,hI,hK,hU,hY]

theorem card_seed (hp : p = 2^c) :
    Fintype.card (Seed64 p k r u) = 2 ^ plen p k r u c := by
  let e : Seed64 p k r u ≃
      (Fin k → Fin p → Bool) × (Fin k → Fin p) ×
      (Fin k → Fin r → Bool) × (Fin u → Bool) × (Fin k → Fin p → Bool) := {
    toFun := fun s => (s.X, s.I, s.R, s.U, s.Y)
    invFun := fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro q; rcases q with ⟨a,b,c,d,e⟩; rfl
  }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, plen, hp,
    ← pow_mul, ← pow_add]
  congr 1
  ring

abbrev Sample (p k r u z : ℕ) := Seed64 p k r u × (Fin z → Bool)

def pack (c : ℕ) (s : Sample p k r u z × (Fin t → Bool)) :=
  packed c s.1.1 ++ List.ofFn s.1.2 ++ List.ofFn s.2

theorem pack_len (s : Sample p k r u z × (Fin t → Bool)) :
    (pack c s).length = plen p k r u c + z + t := by
  simp [pack, packed_len, Nat.add_assoc]

theorem cube_card (d : ℕ) : (cube d).card = 2^d := by
  unfold cube Levin2003.cube
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

theorem pack_bij (hp : p = 2^c) (he : plen p k r u c + z + t = n) :
    Set.BijOn (@pack p k r u z t c) ↑(Finset.univ : Finset (Sample p k r u z × (Fin t → Bool))) ↑(cube n) := by
  let A := Finset.univ (α := Sample p k r u z × (Fin t → Bool))
  have hi : Function.Injective (@pack p k r u z t c) := by
    intro x y h
    obtain ⟨h1,h2⟩ := List.append_inj h (by simp [packed_len])
    obtain ⟨h3,h4⟩ := List.append_inj h1 (by simp [packed_len])
    exact Prod.ext (Prod.ext (packed_inj hp h3) (List.ofFn_injective h4)) (List.ofFn_injective h2)
  have hm : A.image (pack c) ⊆ cube n :=
    Finset.image_subset_iff.mpr (fun _ _ => mem_cube_iff_length.mpr ((pack_len _).trans he))
  have heq : A.image (pack c) = cube n := by
    apply Finset.eq_of_subset_of_card_le hm
    rw [Finset.card_image_of_injective _ hi, cube_card, ← he]
    simp [A,Sample,card_seed hp,pow_add]
  refine ⟨fun x hx => hm (Finset.mem_image_of_mem _ hx), hi.injOn,?_⟩
  intro w hw
  obtain ⟨s,hs,e⟩ := Finset.mem_image.mp (heq.symm ▸ (show w ∈ cube n from hw) :
    w ∈ A.image (pack c))
  exact ⟨s,hs,e⟩

end HILL.PRG.Realizes


namespace HILL.PRG.Realizes

open scoped Classical
set_option maxHeartbeats 2500000
variable {α : Type} {i : α → Bits} {m k r u c z t : α → ℕ}

theorem R.unpack (hm : N i m) (hk : N i k) (hr : N i r) (hu : N i u) (hc : N i c)
    (hz : N i z) (he : ∀ a, m a = 2^c a)
    (s : (a : α) → Sample (m a) (k a) (r a) (u a) (z a) × (Fin (t a) → Bool))
    (hs : R i (fun a => pack (c a) (s a))) :
    R i (fun a => encodeSeed64 (s a).1.1) ∧ R i (fun a => List.ofFn (s a).1.2) := by
  let X := fun a => join (fun j => List.ofFn ((s a).1.1.X j))
  let I := fun a => join (fun j => compact (c a) ((s a).1.1.I j))
  let K := fun a => join (fun j => List.ofFn ((s a).1.1.R j))
  let U := fun a => List.ofFn (s a).1.1.U
  let Y := fun a => join (fun j => List.ofFn ((s a).1.1.Y j))
  let Z := fun a => List.ofFn (s a).1.2
  let T := fun a => List.ofFn (s a).2
  have hp : R i (fun a => X a ++ (I a ++ (K a ++ (U a ++ (Y a ++ (Z a ++ T a)))))) :=
    hs.congr (by intro a; simp only [pack,packed,List.append_assoc,X,I,K,U,Y,Z,T])
  obtain ⟨hX,h1⟩ := hp.split (hk.mul hm) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨hI,h2⟩ := h1.split (hk.mul hc) (fun _ => join_len _ (fun _ => compact_len _))
  obtain ⟨hK,h3⟩ := h2.split (hk.mul hr) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨hU,h4⟩ := h3.split hu (fun _ => List.length_ofFn)
  obtain ⟨hY,h5⟩ := h4.split (hk.mul hm) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨hZ,_⟩ := h5.split hz (fun _ => List.length_ofFn)
  have hJ := R.decode (j := fun p : Row k => (s p.1).1.1.I p.2)
    (hm.lift k) (hc.lift k) (fun p => he p.1)
    (hI.chunk hc (fun _ _ => compact_len _))
  have hJ' := R.flat (f := fun a j => indexBits ((s a).1.1.I j)) hk hJ
  exact ⟨(((hX.append hJ').append hK).append hU).append hY,hZ⟩

structure Data where
  F : FunEns
  k : ℕ → ℕ
  h : HashFamily
  hp : HashFamily
  hF : F.PTime (fun _ => 0)
  hk : PTimeParam k
  hh : h.PTime
  hh' : hp.PTime
  hin : ∀ n, 1 ≤ n → h.inLen n = n
  hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2*n)
  hpin : ∀ n, 1 ≤ n → hp.inLen n = k n
  hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n
  hfe : IsFalseEntropy64 F h hp k

namespace Data
variable (D : Data)
noncomputable section

def a := m64 D.F D.k
def d (m : ℕ) := outLen64 D.F D.h D.hp m (D.k m)
def bits (n : ℕ) := plen (scale n) (D.k (scale n)) (D.h.keyLen (scale n))
    (D.hp.keyLen (scale n)) (width n) + D.a (scale n)

abbrev S (m : ℕ) :=
  Sample m (D.k m) (D.h.keyLen m) (D.hp.keyLen m) (D.a m)
def structured (b : Bool) (m : ℕ) (s : D.S m) : Out64 m (D.k m) :=
  if b then outE64 D.F D.h D.hp m (D.k m) (D.a m) s.1 s.2
  else outD64 D.F D.h D.hp m (D.k m) s.1
def raw (b : Bool) (m : ℕ) (s : D.S m) :=
  encodeOut64 D.F D.h D.hp m (D.k m) (D.structured b m s)
def adv (n : ℕ) := D.a (scale n)

theorem lengths (hm : N i m) (hz : N i (fun a => D.a (m a)))
    (hpos : ∀ a, 1 ≤ m a) :
    N i (fun a => D.k (m a)) ∧
    N i (fun a => D.h.keyLen (m a)) ∧
    N i (fun a => D.hp.keyLen (m a)) ∧
    N i (fun a => D.d (m a)) := by
  have h1 : N i (fun a => D.h.outLen (m a)) :=
    (hm.add ((N.const i 2).mul hm).clog).congr (fun a => (D.hout _ (hpos a)).symm)
  have h2 : N i (fun a => D.hp.outLen (m a)) :=
    hz.congr (fun a => (D.hpout _ (hpos a)).symm)
  have hk := hm.param D.hk
  have hr := hm.keyLen D.hh h1
  have hu := hm.keyLen D.hh' h2
  exact ⟨hk,hr,hu, ((h2.add (hk.mul ((((hm.param D.hF.2.1).add h1).add hm).add hr))).add hu).add
    (hk.mul hm)⟩

theorem evalR {n : α → ℕ} (hn : N i n)
    (ha : N i (fun a => D.adv (n a))) (b : Bool)
    (s : (a : α) → D.S (scale (n a)) × (Fin (t a) → Bool))
    (hs : R i (fun a => pack (width (n a)) (s a))) :
    R i (fun a => D.raw b (scale (n a)) (s a).1) := by
  have hm := hn.scale
  obtain ⟨hk,hr,hu,_⟩ := D.lengths hm ha (fun a => le_trans (Nat.le_add_left ..) (scale_ge _))
  obtain ⟨hx,hy⟩ := R.unpack hm hk hr hu (hn.add (N.const i 1)).clog ha (fun _ => rfl) s hs
  cases b
  · obtain ⟨M,hM,e⟩ := D.hfe.2.2.2.1
    exact ((hm.encA ha hx).run hM).congr (fun a => e _ _)
  · obtain ⟨M,hM,e⟩ := D.hfe.2.2.2.2.1
    exact ((hm.encA ha (hx.append hy)).run hM).congr (fun a => e _ _ _)

end
end Data
end HILL.PRG.Realizes


namespace HILL.PRG.Realizes
open scoped Classical
open WordCodecs
set_option maxHeartbeats 1800000
theorem pad_len (x : Bits) (d : ℕ) : (padTo x d).length = d := by
  simp only [padTo,List.length_append,List.length_replicate,List.length_take]
  omega

theorem pad_inj {x y : Bits} {d : ℕ} (h : x.length = y.length) (h1 : x.length ≤ d)
    (he : padTo x d = padTo y d) : x = y := by
  have hy : y.length ≤ d := h ▸ h1
  simp only [padTo,List.take_of_length_le h1,List.take_of_length_le hy] at he
  exact (List.append_inj he h).1

theorem index_inj {m : ℕ} : Function.Injective (@indexBits m) := by
  intro x y h
  have hh := congrArg (fun z => (unaryParameter z).length) h
  simp only [indexBits,List.append_assoc,List.singleton_append,unaryParameter_replicate,
    List.length_replicate] at hh
  exact Fin.ext hh

namespace Data
noncomputable section
variable (D : Data) {m : ℕ}
abbrev RowT (m : ℕ) := Bits × Bits × Fin m × Bits

def rlen (m : ℕ) := D.F.ℓ m + D.h.outLen m + m + D.h.keyLen m
def row (x : RowT m) :=
  padTo x.1 (D.F.ℓ m) ++ padTo x.2.1 (D.h.outLen m) ++
      indexBits x.2.2.1 ++ padTo x.2.2.2 (D.h.keyLen m)
def RowValid (x : RowT m) : Prop :=
  x.1.length = D.F.ℓ m ∧
  x.2.1.length = x.2.2.1.val + Nat.clog 2 (2*m) ∧
  x.2.2.2.length = D.h.keyLen m

def Valid (o : Out64 m (D.k m)) : Prop :=
  o.1.length = D.hp.outLen m ∧ (∀ j, D.RowValid (o.2.1 j)) ∧
  o.2.2.1.length = D.hp.keyLen m

theorem valid (hf : ∀ n, D.F.t n = n) (b : Bool) (hm : 1 ≤ m) (s : D.S m) : D.Valid (D.structured b m s) := by
  obtain ⟨M,hM,h⟩ := D.hF.2.2.2
  obtain ⟨H,hH,hh⟩ := D.hh.2.2.2.2
  obtain ⟨P,hP,hp⟩ := D.hh'.2.2.2.2
  have hr (j : Fin (D.k m)) :
      D.RowValid (fPrime64 D.F D.h m (s.1.X j) (s.1.I j) (s.1.R j)) := by
    refine ⟨(h m _ (mem_cube_iff_length.mpr ?_)).2, ?_,List.length_ofFn⟩
    · rw [List.length_ofFn,hf]
    · have he := (hh m (List.ofFn (s.1.R j)) (List.ofFn (s.1.X j))
        (mem_cube_iff_length.mpr List.length_ofFn)
        (mem_cube_iff_length.mpr (by rw [List.length_ofFn,D.hin _ hm]))).2
      simp only [fPrime64,List.length_take,he,D.hout _ hm]
      exact Nat.min_eq_left (Nat.add_le_add_right (s.1.I j).isLt.le _)
  cases b
  · refine ⟨?_,hr,List.length_ofFn⟩
    exact (hp m _ _ (mem_cube_iff_length.mpr List.length_ofFn)
      (mem_cube_iff_length.mpr (by rw [List.length_ofFn,D.hpin _ hm]))).2
  · refine ⟨?_,hr,List.length_ofFn⟩
    exact List.length_ofFn.trans (D.hpout _ hm).symm

theorem row_len (x : RowT m) : (D.row x).length = D.rlen m := by
  simp only [row,rlen,List.length_append,pad_len,index_len]

theorem row_inj (hm : 1 ≤ m) {x y : RowT m} (hx : D.RowValid x) (hy : D.RowValid y)
    (h : D.row x = D.row y) : x = y := by
  simp only [row,List.append_assoc] at h
  obtain ⟨h1,h⟩ := List.append_inj h (by rw [pad_len,pad_len])
  obtain ⟨h2,h⟩ := List.append_inj h (by rw [pad_len,pad_len])
  obtain ⟨h3,h4⟩ := List.append_inj h (by rw [index_len,index_len])
  have he := index_inj h3
  refine Prod.ext (pad_inj (hx.1.trans hy.1.symm) hx.1.le h1)
    (Prod.ext (pad_inj ?_ ?_ h2) (Prod.ext he
      (pad_inj (hx.2.2.trans hy.2.2.symm) hx.2.2.le h4)))
  · rw [hx.2.1,hy.2.1,he]
  · rw [hx.2.1,D.hout _ hm]
    exact Nat.add_le_add_right x.2.2.1.isLt.le _

def code (m : ℕ) (o : Out64 m (D.k m)) := encodeOut64 D.F D.h D.hp m (D.k m) o

theorem code_len (o : Out64 m (D.k m)) : (D.code m o).length = D.d m := by
  change (padTo o.1 (D.hp.outLen m) ++ join (fun j => D.row (o.2.1 j)) ++
    padTo o.2.2.1 (D.hp.keyLen m) ++ join (fun j => List.ofFn (o.2.2.2 j))).length = _
  rw [List.length_append,List.length_append,List.length_append,pad_len,pad_len,
    join_len _ (fun _ => D.row_len _), join_len _ (fun _ => List.length_ofFn)]
  rfl

theorem code_inj (hm : 1 ≤ m) {o o' : Out64 m (D.k m)}
    (ho : D.Valid o) (ho' : D.Valid o') (he : D.code m o = D.code m o') : o = o' := by
  change padTo o.1 (D.hp.outLen m) ++ join (fun j => D.row (o.2.1 j)) ++
      padTo o.2.2.1 (D.hp.keyLen m) ++ join (fun j => List.ofFn (o.2.2.2 j)) =
    padTo o'.1 (D.hp.outLen m) ++ join (fun j => D.row (o'.2.1 j)) ++
      padTo o'.2.2.1 (D.hp.keyLen m) ++ join (fun j => List.ofFn (o'.2.2.2 j)) at he
  simp only [List.append_assoc] at he
  obtain ⟨h1,he⟩ := List.append_inj he (by rw [pad_len,pad_len])
  obtain ⟨h2,he⟩ := List.append_inj he (by rw [join_len _ (fun _ => D.row_len _),
    join_len _ (fun _ => D.row_len _)])
  obtain ⟨h3,h4⟩ := List.append_inj he (by rw [pad_len,pad_len])
  refine Prod.ext (pad_inj (ho.1.trans ho'.1.symm) ho.1.le h1)
    (Prod.ext ?_ (Prod.ext (pad_inj (ho.2.2.trans ho'.2.2.symm) ho.2.2.le h3) ?_))
  · exact funext fun j => D.row_inj hm (ho.2.1 j) (ho'.2.1 j)
      (congrFun (join_inj (fun _ => D.row_len _) (fun _ => D.row_len _) h2) j)
  · exact funext fun j => List.ofFn_injective
      (congrFun (join_inj (fun _ => List.length_ofFn) (fun _ => List.length_ofFn) h4) j)

end
end Data
end HILL.PRG.Realizes

namespace HILL.PRG

open scoped BigOperators

section Reindex

variable {A B C : Type*}

theorem finset_card_eq_of_bijOn {f : A → B} {S : Finset A} {T : Finset B}
    (h : Set.BijOn f ↑S ↑T) : S.card = T.card :=
  Finset.card_bij (fun x _ => f x) h.mapsTo h.injOn (fun _ hb => by
    obtain ⟨x, hx, he⟩ := h.surjOn hb
    exact ⟨x, hx, he⟩)

/-- A bijection of finite seed sets preserves all image probabilities. -/
theorem lawOn_eq_of_bijOn [DecidableEq C] {f : A → B} {S : Finset A} {T : Finset B}
    (h : Set.BijOn f ↑S ↑T) (g : B → C) :
    lawOn S (g ∘ f) = lawOn T g := by
  funext y
  unfold lawOn
  rw [finset_card_eq_of_bijOn h]
  congr 2
  apply finset_card_eq_of_bijOn (f := f)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxS, hxG⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h.mapsTo hxS, hxG⟩
  · intro x hx y hy hxy
    exact h.injOn (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  · intro x hx
    obtain ⟨hxT, hxG⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, rfl⟩ := h.surjOn hxT
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hxG⟩, rfl⟩

theorem entropyOf_eq_of_bijOn [DecidableEq C] {f : A → B} {S : Finset A} {T : Finset B}
    (h : Set.BijOn f ↑S ↑T) (g : B → C) :
    entropyOf S (g ∘ f) = entropyOf T g := by
  unfold entropyOf
  rw [lawOn_eq_of_bijOn h g]
  congr 1
  ext z
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, h.mapsTo hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    exact ⟨x, hx, rfl⟩

theorem entropyOf_injective_map [DecidableEq B] [DecidableEq C] (S : Finset A) (f : A → B)
    (g : B → C) (h : Set.InjOn g ↑(S.image f)) :
    entropyOf S (g ∘ f) = entropyOf S f := by
  classical
  unfold entropyOf shannonOn
  rw [← Finset.image_image, Finset.sum_image h]
  apply Finset.sum_congr rfl
  intro y hy
  have hFilter : S.filter (fun x => (g ∘ f) x = g y) = S.filter (fun x => f x = y) := by
    ext x
    simp only [Finset.mem_filter, Function.comp_apply]
    exact and_congr_right (fun hx => h.eq_iff (Finset.mem_image_of_mem f hx) hy)
  simp only [lawOn, hFilter]

/-- Appending two fixed-width words gives a bijection with the longer cube. -/
theorem append_bijOn (L R : ℕ) :
    Set.BijOn (fun p : Bits × Bits => p.1 ++ p.2) ↑(cube L ×ˢ cube R) ↑(cube (L + R)) := by
  constructor
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    simp [mem_cube_iff_length, mem_cube_iff_length.mp h₁, mem_cube_iff_length.mp h₂]
  constructor
  · intro p hp q hq he
    have hpL := mem_cube_iff_length.mp (Finset.mem_product.mp hp).1
    have hqL := mem_cube_iff_length.mp (Finset.mem_product.mp hq).1
    exact Prod.ext (by simpa only [List.take_left' hpL, List.take_left' hqL] using
        (congrArg (List.take L) he))
      (by simpa only [List.drop_left' hpL, List.drop_left' hqL] using (congrArg (List.drop L) he))
  · intro x hx
    have hxlen := mem_cube_iff_length.mp hx
    exact ⟨(x.take L, x.drop L), Finset.mem_product.mpr
      ⟨mem_cube_iff_length.mpr (by simp [hxlen]), mem_cube_iff_length.mpr (by simp [hxlen])⟩,
      List.take_append_drop L x⟩

end Reindex

end HILL.PRG
namespace HILL.PRG

open scoped BigOperators

theorem lawOn_congr {A B : Type*} [DecidableEq B]
    (S : Finset A) {f g : A → B} (h : Set.EqOn f g ↑S) :
    lawOn S f = lawOn S g := by
  funext b
  unfold lawOn
  have hFilter : S.filter (fun x => f x = b) = S.filter (fun x => g x = b) :=
    Finset.ext (fun x => by
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hx => by rw [h hx]))
  rw [hFilter]

theorem lawOn_ignore_right {A B C : Type*} [DecidableEq C]
    (S : Finset A) (T : Finset B) (hT : T.Nonempty) (f : A → C) :
    lawOn (S ×ˢ T) (f ∘ Prod.fst) = lawOn S f := by
  funext y
  unfold lawOn
  have hFilter : (S ×ˢ T).filter (fun p => (f ∘ Prod.fst) p = y) =
      S.filter (fun x => f x = y) ×ˢ T := by
    ext ⟨x, z⟩
    simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hFilter]
  simp only [Finset.card_product, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hT.card_ne_zero : (T.card : ℝ) ≠ 0)]

end HILL.PRG


namespace HILL.PRG.Realizes
open scoped Classical
set_option maxHeartbeats 2500000

theorem ignoreTail {α β γ : Type*} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq γ]
    (f : α → γ) :
    lawOn (Finset.univ : Finset (α × β)) (f ∘ Prod.fst) = lawOn Finset.univ f := by
  rw [← Finset.univ_product_univ]
  exact lawOn_ignore_right _ _ Finset.univ_nonempty _

theorem entropyTail {α β γ : Type*} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq γ]
    (f : α → γ) :
    entropyOf (Finset.univ : Finset (α × β)) (f ∘ Prod.fst) = entropyOf Finset.univ f := by
  unfold entropyOf
  rw [ignoreTail]
  congr 1
  ext y
  simp [Function.comp]

theorem entropySup {α γ : Type*} [DecidableEq γ] (S : Finset α) (Y : Finset γ)
    (f : α → γ) (h : ∀ x ∈ S, f x ∈ Y) :
    shannonOn Y (lawOn S f) = entropyOf S f := by
  unfold entropyOf shannonOn
  symm
  refine Finset.sum_subset (Finset.image_subset_iff.mpr h) ?_
  intro y _ hy
  have he : S.filter (fun x => f x = y) = ∅ := Finset.filter_eq_empty_iff.mpr
    (fun x hx he => hy (Finset.mem_image.mpr ⟨x,hx,he⟩))
  simp [lawOn,he]

theorem weighted {α : Type*} (S : Finset α) (Y : Finset Bits) (f : α → Bits)
    (h : ∀ x ∈ S, f x ∈ Y) (g : Bits → ℝ) :
    (∑ y ∈ Y, lawOn S f y * g y) = (∑ x ∈ S, g (f x)) / S.card := by
  have hWeight (y : Bits) : ((S.filter fun x => f x = y).card : ℝ) * g y =
      ∑ x ∈ S, if f x = y then g y else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [lawOn, div_mul_eq_mul_div, hWeight, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  simp [Finset.sum_ite_eq, h x hx]

namespace Data
noncomputable section
variable (D : Data)

def old (b : Bool) (m : ℕ) :=
  if b then binaryLawE64 D.F D.h D.hp m (D.k m) (D.a m)
  else binaryLawD64 D.F D.h D.hp m (D.k m)

def ent (b : Bool) (m : ℕ) :=
  if b then entropyE64 D.F D.h D.hp m (D.k m) (D.a m)
  else entropyD64 D.F D.h D.hp m (D.k m)

theorem old_raw (b : Bool) (m : ℕ) :
    D.old b m = lawOn Finset.univ (D.raw b m) := by
  cases b
  · exact (ignoreTail (β := Fin (D.a m) → Bool)
      (fun s => encodeOut64 D.F D.h D.hp m (D.k m) (outD64 D.F D.h D.hp m (D.k m) s))).symm
  · rfl

theorem ent_structured (b : Bool) (m : ℕ) :
    D.ent b m = entropyOf Finset.univ (D.structured b m) := by
  cases b
  · exact (entropyTail (β := Fin (D.a m) → Bool) (outD64 D.F D.h D.hp m (D.k m))).symm
  · rfl

theorem raw_len (b : Bool) (m : ℕ) (s : D.S m) :
    (D.raw b m s).length = D.d m := D.code_len (D.structured b m s)

theorem ent_raw (hf : ∀ n, D.F.t n = n) (b : Bool) (m : ℕ) (hm : 1 ≤ m) :
    entropyOf Finset.univ (D.raw b m) = D.ent b m := by
  rw [D.ent_structured]
  refine entropyOf_injective_map _ (D.structured b m) (D.code m) ?_
  intro x hx y hy he
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s',_,rfl⟩ := Finset.mem_image.mp hy
  exact D.code_inj hm (D.valid hf b hm s) (D.valid hf b hm s') he

end
end Data
end HILL.PRG.Realizes

namespace HILL.PRG.Realizes
theorem ptimeParamIsPoly : ∀ k, PTimeParam k → IsPoly k := by
  intro k hk
  obtain ⟨c, _, hc⟩ := hk.1
  let d := max (k 0) c
  refine ⟨d, fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_left _ _).trans (Nat.le_add_left _ _)
  · have hn' : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hu : k n ≤ c*n^c := by
      apply Nat.cast_le (α := ℝ) |>.mp
      simpa only [Nat.cast_mul, Nat.cast_pow] using (hc n hn').2
    exact hu.trans ((Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hn'
      (le_max_right _ _))).trans (Nat.le_add_right _ _))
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

theorem poly_const (c : ℕ) : IsPoly (fun _ => c) :=
  ⟨c, fun _ => Nat.le_add_left _ _⟩

theorem poly_pow {p : ℕ → ℕ} (hp : IsPoly p) (d : ℕ) : IsPoly (fun n => p n ^ d) := by
  induction d with
  | zero => simpa using poly_const 1
  | succ d ih => simpa only [pow_succ] using poly_mul ih hp

theorem poly_comp {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p (q n)) := by
  obtain ⟨c,hc⟩ := hp
  exact isPoly_of_le (fun n => hc (q n))
    (poly_add (poly_mul (poly_const c) (poly_pow hq c)) (poly_const c))

end HILL.PRG.Realizes


namespace HILL.PRG.Realizes
set_option maxHeartbeats 1800000

theorem poly_id : IsPoly id :=
  ⟨1,fun n => by simp⟩

theorem poly_scale : IsPoly scale :=
  isPoly_of_le scale_le (poly_mul (poly_const 2) (poly_add poly_id (poly_const 1)))

theorem poly_width : IsPoly width :=
  isPoly_of_le (fun _ => Nat.lt_two_pow_self.le) poly_scale

theorem param_mono {f : ℕ → ℝ} {p : ℕ → ℕ} (hp : IsPoly p)
    (h1 : ∀ n, 1 ≤ f n) (hu : ∀ n, f n ≤ p n) : PolyParam f := by
  obtain ⟨c,hc⟩ := hp
  let b := 2*c+1
  refine ⟨b,by unfold b; omega,fun n hn => ?_⟩
  have hb : 1 ≤ (b : ℝ) := Nat.one_le_cast.mpr (by unfold b; omega)
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hb' : 1 ≤ (b : ℝ) * (n : ℝ)^b := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hn')
  refine ⟨(div_le_one_of_le₀ hb' (zero_le_one.trans hb')).trans (h1 n),
    (hu n).trans ?_⟩
  have he : p n ≤ b * n^b := by
    calc
      _ ≤ _ := hc n
      _ ≤ c * n^b + c * n^b := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by unfold b; omega)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by unfold b; omega)
  exact_mod_cast he

theorem N.pow {α : Type} {i : α → Bits} {n : α → ℕ} (h : N i n) (c : ℕ) :
    N i (fun a => (n a)^c) := by
  induction c with
  | zero => simpa using N.const i 1
  | succ c ih => simpa only [pow_succ] using ih.mul h

theorem majorant {p : ℕ → ℕ} (hp : IsPoly p) :
    ∃ q, PTimeParam q ∧ ∀ n, p n ≤ q n := by
  obtain ⟨c,hc⟩ := hp
  let q (n : ℕ) := c*n^c+c+1
  have hq : IsPoly q :=
    poly_add (poly_add (poly_mul (poly_const c) (poly_pow poly_id c)) (poly_const c))
      (poly_const 1)
  refine ⟨q, ⟨param_mono hq (fun n => Nat.one_le_cast.mpr (Nat.le_add_left ..))
    (fun _ => le_rfl),?_⟩,fun n => (hc n).trans (Nat.le_succ _)⟩
  let i := (id : Bits → Bits)
  have hn := (R.input i).len
  have hm := (((N.const i c).mul (hn.pow c)).add (N.const i c)).add (N.const i 1)
  obtain ⟨M,hM,e⟩ := hm
  exact (show M = fun w => List.replicate (q w.length) true from funext e) ▸ hM

theorem scale_pos (n : ℕ) : 1 ≤ scale n := (Nat.le_add_left _ _).trans (scale_ge n)

namespace Data
noncomputable section
variable (D : Data)

theorem poly_adv : IsPoly D.adv := poly_comp (p := D.a) (q := scale) D.hfe.2.1 poly_scale

theorem poly_bits : IsPoly D.bits := by
  have hk := poly_comp (ptimeParamIsPoly _ D.hk) poly_scale
  have hr := poly_comp D.hh.1 poly_scale
  have hu := poly_comp D.hh'.1 poly_scale
  exact poly_add
    (poly_add (poly_add (poly_add (poly_add (poly_mul hk poly_scale)
      (poly_mul hk poly_width)) (poly_mul hk hr)) hu) (poly_mul hk poly_scale)) D.poly_adv

theorem poly_out : IsPoly (fun n => D.d (scale n)) := by
  have hk := ptimeParamIsPoly _ D.hk
  have hl := ptimeParamIsPoly _ D.hF.2.1
  have hy := D.hh.2.2.1
  have hm := D.hh'.2.2.1
  have hr := D.hh.1
  have hu := D.hh'.1
  have he : IsPoly D.d := poly_add
    (poly_add (poly_add hm (poly_mul hk (poly_add (poly_add (poly_add hl hy) poly_id) hr))) hu)
    (poly_mul hk poly_id)
  exact poly_comp he poly_scale
end
end Data
end HILL.PRG.Realizes


namespace HILL.PRG.Realizes
namespace Data
open scoped Classical
noncomputable section

set_option maxHeartbeats 2500000
variable (D : Data)

abbrev Draw (q : ℕ → ℕ) (n : ℕ) :=
  D.S (scale n) × (Fin (q n - D.bits n) → Bool)

theorem bij (q : ℕ → ℕ) (hb : ∀ n, D.bits n ≤ q n) (n : ℕ) :
    Set.BijOn (fun s : D.Draw q n => pack (width n) s)
      ↑(Finset.univ : Finset (D.Draw q n)) ↑(cube (q n)) :=
  pack_bij rfl (Nat.add_sub_of_le (hb n))

def image (q : ℕ → ℕ) (b : Bool) (n : ℕ) (s : D.S (scale n)) :=
  padTo (D.raw b (scale n) s) (q n)

theorem gen (q : ℕ → ℕ) (hq : PTimeParam q) (hb : ∀ n, D.bits n ≤ q n)
    (hd : ∀ n, D.d (scale n) ≤ q n) (b : Bool) :
    ∃ G : FunEns, G.PTime D.adv ∧ G.t = q ∧ G.ℓ = q ∧
      ∀ n, G.law D.adv n = lawOn Finset.univ (D.image q b n) := by
  let A := Σ n, D.Draw q n
  let n := fun x : A => x.1
  let s := fun x : A => x.2
  let i := fun x : A => encAdvice (n x) (D.adv (n x)) (pack (width (n x)) (s x))
  have hi : R i i := R.input _
  have hn : N i n := hi.first
  have ha : N i (fun x => D.adv (n x)) := hi.rest.first
  have hr := D.evalR hn ha b s hi.rest.rest
  have heval : R i (fun x => D.image q b (n x) (s x).1) :=
    hr.pad (hn.param hq) (fun x => (D.raw_len _ _ _).le.trans (hd _))
  obtain ⟨M,hM,e⟩ := heval
  let G : FunEns := ⟨q,q,fun a m w => M (encAdvice m a w)⟩
  have he (m : ℕ) (v : D.Draw q m) :
      G.f (D.adv m) m (pack (width m) v) = D.image q b m v.1 := e ⟨m,v⟩
  refine ⟨G,⟨hq,hq,D.poly_adv,M,hM,?_⟩, rfl,rfl,?_⟩
  · intro m w hw
    obtain ⟨v,_,rfl⟩ := (D.bij q hb m).surjOn hw
    refine ⟨rfl,?_⟩
    rw [he]
    exact pad_len _ _
  · intro m
    change lawOn (cube (q m)) (G.f (D.adv m) m) = _
    rw [← lawOn_eq_of_bijOn (D.bij q hb m)]
    have hev : G.f (D.adv m) m ∘ (fun v : D.Draw q m => pack (width m) v) =
        D.image q b m ∘ Prod.fst := funext (he m)
    rw [hev,ignoreTail]

theorem ent_image (hf : ∀ n, D.F.t n = n)
    (q : ℕ → ℕ) (hd : ∀ n, D.d (scale n) ≤ q n) (b : Bool) (n : ℕ) :
    shannonOn (cube (q n)) (lawOn Finset.univ (D.image q b n)) = D.ent b (scale n) := by
  rw [entropySup _ (cube (q n)) (D.image q b n) (fun x _ => mem_cube_iff_length.mpr (pad_len _ _)),
    ← D.ent_raw hf b (scale n) (scale_pos _)]
  refine entropyOf_injective_map _ (D.raw b (scale n)) (fun x => padTo x (q n)) ?_
  intro x hx y hy he
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
  exact pad_inj ((D.raw_len _ _ _).trans (D.raw_len _ _ _).symm)
    ((D.raw_len _ _ _).le.trans (hd n)) he

end
end Data
end HILL.PRG.Realizes

namespace HILL.PRG.HybridTape

theorem mem_cube_length (w : Bits) (n : ℕ) :
    w ∈ cube n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · intro hw
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

theorem cube_nonempty (n : ℕ) : (cube n).Nonempty :=
  ⟨List.replicate n false, (mem_cube_length _ _).2 (List.length_replicate ..)⟩

theorem uniformProb_congr_on {α : Type*} [DecidableEq α]
    (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ S, P x ↔ Q x) :
    uniformProb S P = uniformProb S Q := by
  unfold uniformProb
  rw [Finset.filter_congr h]

theorem uniformProb_image_of_injOn {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : Set.InjOn f (S : Set α))
    (P : β → Prop) [DecidablePred P] :
    uniformProb (S.image f) P = uniformProb S (fun x => P (f x)) := by
  have hf' : Set.InjOn f ((S.filter (fun x => P (f x))) : Set α) := by
    intro x hx y hy hxy
    exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  unfold uniformProb
  rw [Finset.filter_image, Finset.card_image_iff.mpr hf', Finset.card_image_iff.mpr hf]

theorem append_injOn (m n : ℕ) :
    Set.InjOn (fun q : Bits × Bits => q.1 ++ q.2)
      (((cube m).product (cube n)) : Set (Bits × Bits)) := by
  intro x hx y hy hxy
  have hx' := (mem_cube_length x.1 m).1 (Finset.mem_product.mp hx).1
  have hy' := (mem_cube_length y.1 m).1 (Finset.mem_product.mp hy).1
  obtain ⟨hl, hr⟩ := List.append_inj hxy (hx'.trans hy'.symm)
  exact Prod.ext hl hr

theorem cube_append_image (m n : ℕ) :
    ((cube m).product (cube n)).image (fun q : Bits × Bits => q.1 ++ q.2) =
      cube (m + n) := by
  ext w
  constructor
  · intro hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hq
    apply (mem_cube_length _ _).2
    simp only [List.length_append, (mem_cube_length _ _).1 hu, (mem_cube_length _ _).1 hv]
  · intro hw
    have hlen := (mem_cube_length w (m + n)).1 hw
    refine Finset.mem_image.mpr ⟨(w.take m, w.drop m), ?_, List.take_append_drop m w⟩
    apply Finset.mem_product.mpr
    constructor
    · apply (mem_cube_length _ _).2
      simp only [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right m n)]
    · apply (mem_cube_length _ _).2
      simp only [List.length_drop, hlen, Nat.add_sub_cancel_left]

/-- Two contiguous tape blocks are exactly independent uniform bit strings. -/
theorem uniformProb_split (m n : ℕ) (P : Bits → Bits → Prop)
    [DecidableRel P] :
    uniformProb (cube (m + n)) (fun r => P (r.take m) (r.drop m)) =
      uniformProb ((cube m).product (cube n)) (fun q => P q.1 q.2) := by
  classical
  rw [← cube_append_image m n]
  rw [uniformProb_image_of_injOn _ _ (append_injOn m n)]
  apply uniformProb_congr_on
  intro q hq
  have hlen := (mem_cube_length q.1 m).1 (Finset.mem_product.mp hq).1
  simp only [← hlen, List.take_left, List.drop_left]

theorem uniformProb_product_left {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (hT : T.Nonempty)
    (P : α → Prop) [DecidablePred P] :
    uniformProb (S.product T) (fun q => P q.1) = uniformProb S P := by
  have hfilter : (S.product T).filter (fun q => P q.1) = (S.filter P).product T := by
    ext q
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hs, ht⟩, hp⟩
      exact ⟨⟨hs, hp⟩, ht⟩
    · rintro ⟨⟨hs, hp⟩, ht⟩
      exact ⟨⟨hs, ht⟩, hp⟩
  unfold uniformProb
  rw [hfilter]
  simp only [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hT.card_ne_zero)

/-- Extra independent padding is irrelevant to an event using only a prefix. -/
theorem uniformProb_take_add (m n : ℕ) (P : Bits → Prop) [DecidablePred P] :
    uniformProb (cube (m + n)) (fun r => P (r.take m)) = uniformProb (cube m) P := by
  have h := uniformProb_split m n (fun x _ => P x)
  exact h.trans (uniformProb_product_left _ _ (cube_nonempty n) P)

/-- The padding identity uses only a bound on the tape length, not its computability. -/
theorem uniformProb_take_of_le (m L : ℕ) (h : m ≤ L)
    (P : Bits → Prop) [DecidablePred P] :
    uniformProb (cube L) (fun r => P (r.take m)) = uniformProb (cube m) P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact uniformProb_take_add m d P

end HILL.PRG.HybridTape


namespace HILL.PRG.Realizes
open scoped Classical
open HybridTape
set_option maxHeartbeats 2800000

def coins (A : Adv) (j : ℕ → ℕ) (m : ℕ) := (m+1) * A.coins (j m) + j m

theorem coinsPoly (A : Adv) (j : ℕ → ℕ) (hj : ∀ m, j m ≤ m) : IsPoly (coins A j) := by
  have h : IsPoly j := isPoly_of_le hj poly_id
  exact poly_add (poly_mul (poly_add poly_id (poly_const 1)) (poly_comp A.coinsPoly h)) h

theorem coins_le (A : Adv) (j : ℕ → ℕ) (m : ℕ) : A.coins (j m) ≤ coins A j m :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans (Nat.le_add_right ..)

variable {α : Type} {i y r : α → Bits} {m : α → ℕ}

theorem recover (A : Adv) (j : ℕ → ℕ) (hj : ∀ m, j m ≤ m)
    (hm : N i m) (hr : R i r)
    (he : ∀ a, (r a).length = coins A j (m a)) :
    N i (fun a => j (m a)) ∧ R i (fun a => (r a).take (A.coins (j (m a)))) := by
  have hL := hr.len.congr he
  have hU := hm.add (N.const i 1)
  have hd : N i (fun a => A.coins (j (m a))) := by
    refine (hL.div hU (fun _ => Nat.succ_pos _)).congr ?_
    intro a
    rw [coins,Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_of_le (hj _)),
      Nat.add_zero]
  refine ⟨(hL.mod hU (fun _ => Nat.succ_pos _)).congr ?_,
    hr.take hd (fun a => (coins_le ..).trans (he a).ge)⟩
  intro a
  rw [coins,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hj _))]

namespace Data
noncomputable section
variable (D : Data)

theorem simulate (q : ℕ → ℕ) (hq : PTimeParam q)
    (hb : ∀ n, D.d (scale n) ≤ q n) (A : Adv)
    (j : ℕ → ℕ) (hj : ∀ m, j m ≤ m) :
    ∃ B : Adv, ∀ m, scale (j m) = m → ∀ w ∈ cube (D.d m),
      acceptProb B m D.a w = acceptProb A (j m) D.adv (padTo w (q (j m))) := by
  let X := {z : ℕ × Bits × Bits //
    scale (j z.1) = z.1 ∧ z.2.1.length = D.d z.1 ∧ z.2.2.length = coins A j z.1}
  let m := fun z : X => z.val.1
  let y := fun z : X => z.val.2.1
  let r := fun z : X => z.val.2.2
  let i := fun z : X => encAdvice (m z) (D.a (m z)) (y z ++ r z)
  have heq (z : X) : scale (j (m z)) = m z := z.property.1
  have hy (z : X) : (y z).length = D.d (m z) := z.property.2.1
  have hr (z : X) : (r z).length = coins A j (m z) := z.property.2.2
  have hi := R.input i
  have hm : N i m := hi.first
  have ha : N i (fun z => D.a (m z)) := hi.rest.first
  have hd := (D.lengths hm ha (fun z => (scale_pos _).trans (heq z).le)).2.2.2
  obtain ⟨hY,hR⟩ := hi.rest.rest.split hd hy
  obtain ⟨hn,hU⟩ := recover A j hj hm hR hr
  have hpad := hY.pad (hn.param hq) (fun z => by rw [hy]; exact (congrArg D.d (heq z)).ge.trans (hb _))
  have hAdv : N i (fun z => D.adv (j (m z))) :=
    ha.congr (fun z => by unfold adv; rw [heq])
  obtain ⟨M,hM,h⟩ := (hn.encA hAdv (hpad.append hU)).run A.polyTime
  let B : Adv := ⟨M,hM,coins A j, coinsPoly A j hj⟩
  refine ⟨B, ?_⟩
  intro l he w hw
  unfold acceptProb
  rw [← uniformProb_take_of_le _ (coins A j l) (coins_le A j l)]
  apply uniformProb_congr_on
  intro u hu
  let z : X := ⟨(l,w,u), he,mem_cube_iff_length.mp hw,mem_cube_iff_length.mp hu⟩
  exact iff_of_eq (congrArg (fun v => v = [true]) (h z))

end
end Data
end HILL.PRG.Realizes


namespace HILL.PRG.Realizes.Data
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable (D : Data)

theorem identity (q : ℕ → ℕ) (A B : Adv) (m n : ℕ) (he : scale n = m)
    (hs : ∀ w ∈ cube (D.d m),
      acceptProb B m D.a w = acceptProb A n D.adv (padTo w (q n))) :
    advantage A n D.adv (q n) (lawOn Finset.univ (D.image q false n))
      (lawOn Finset.univ (D.image q true n)) =
    advantage B m D.a (D.d m) (D.old false m) (D.old true m) := by
  subst m
  have hs' (b : Bool) :
      (∑ w ∈ cube (q n), lawOn Finset.univ (D.image q b n) w * acceptProb A n D.adv w) =
      ∑ w ∈ cube (D.d (scale n)), D.old b (scale n) w * acceptProb B (scale n) D.a w := by
    rw [D.old_raw, weighted _ _ (D.image q b n)
        (fun x _ => mem_cube_iff_length.mpr (pad_len _ _)),
      weighted _ _ _ (fun x _ => mem_cube_iff_length.mpr (D.raw_len _ _ _))]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => (hs _ (mem_cube_iff_length.mpr
      (D.raw_len _ _ x))).symm)
  simp only [advantage,sub_mul,Finset.sum_sub_distrib,hs']

theorem secure (q : ℕ → ℕ) (hq : PTimeParam q) (hb : ∀ n, D.d (scale n) ≤ q n) :
    CompIndist D.adv q
      (fun n => lawOn Finset.univ (D.image q false n))
      (fun n => lawOn Finset.univ (D.image q true n)) := by
  intro A d
  let Bad (m n : ℕ) : Prop := scale n = m ∧
    1 / (n : ℝ)^d ≤ advantage A n D.adv (q n) (lawOn Finset.univ (D.image q false n))
      (lawOn Finset.univ (D.image q true n))
  have choose (m : ℕ) : ∃ l, l ≤ m ∧ ((∃ n, Bad m n) → Bad m l) := by
    by_cases h : ∃ n, Bad m n
    · obtain ⟨n,h⟩ := h
      exact ⟨n,(Nat.le_succ n).trans ((scale_ge n).trans h.1.le), fun _ => h⟩
    · exact ⟨0, Nat.zero_le _,fun he => (h he).elim⟩
  choose j hj hbad using choose
  obtain ⟨B,hB⟩ := D.simulate q hq hb A j hj
  obtain ⟨L,hL⟩ := D.hfe.2.2.2.2.2.1 B d
  refine ⟨max L 2,fun n hn => ?_⟩
  by_contra! h
  let m := scale n
  have hm : n+1 ≤ m := scale_ge n
  obtain ⟨he,hj'⟩ := hbad m ⟨n,rfl,h⟩
  rw [D.identity q A B m (j m) he (hB _ he)] at hj'
  have hpos : 0 < j m := by
    have hsm := scale_le (j m)
    rw [he] at hsm
    omega
  have hdiv : 1 / (m : ℝ)^d ≤ 1 / (j m : ℝ)^d := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.pow_le_pow_left (hj m) d
  exact (hL m (by omega)).not_ge (hdiv.trans hj')

end
end HILL.PRG.Realizes.Data


namespace HILL.PRG.Realizes

set_option maxHeartbeats 1800000

theorem range_ent (n d : ℕ) (f : Bits → Bits) (hf : ∀ x ∈ cube n, f x ∈ cube d) :
    0 ≤ shannonOn (cube d) (lawOn (cube n) f) ∧
    shannonOn (cube d) (lawOn (cube n) f) ≤ n := by
  have hn : 0 < ((cube n).card : ℝ) := by rw [cube_card]; positivity
  have hl (x : Bits) (hx : x ∈ cube n) :
      0 ≤ -Real.logb 2 (lawOn (cube n) f (f x)) ∧
      -Real.logb 2 (lawOn (cube n) f (f x)) ≤ n := by
    let S := (cube n).filter (fun t => f t = f x)
    have hs : 1 ≤ (S.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩)
    have hu : (S.card : ℝ) ≤ (cube n).card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    change 0 ≤ -Real.logb 2 ((S.card : ℝ)/(cube n).card) ∧
      -Real.logb 2 ((S.card : ℝ)/(cube n).card) ≤ n
    refine ⟨neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by positivity)
      (div_le_one_of_le₀ hu hn.le)),?_⟩
    rw [Real.logb_div (by positivity) hn.ne', cube_card, Nat.cast_pow,Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hs]
  have he : shannonOn (cube d) (lawOn (cube n) f) =
      (∑ x ∈ cube n, -Real.logb 2 (lawOn (cube n) f (f x))) / (cube n).card := by
    simpa only [shannonOn,mul_neg] using weighted (cube n) (cube d) f hf
      (fun y => -Real.logb 2 (lawOn (cube n) f y))
  rw [he]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun x hx => (hl x hx).1)) hn.le,
    (div_le_iff₀ hn).mpr ?_⟩
  calc
    _ ≤ ∑ _x ∈ cube n, (n : ℝ) := Finset.sum_le_sum (fun x hx => (hl x hx).2)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem entropyParam (G : FunEns) (a : ℕ → ℕ) (hg : G.PTime a) :
    PolyParam (fun n => shannonOn (cube (G.ℓ n)) (G.law a n) + 1) := by
  obtain ⟨ht,_,_,M,_,e⟩ := hg
  have h (n : ℕ) :
      0 ≤ shannonOn (cube (G.ℓ n)) (G.law a n) ∧
      shannonOn (cube (G.ℓ n)) (G.law a n) ≤ G.t n :=
    range_ent _ _ _ (fun x hx => mem_cube_iff_length.mpr (e n x hx).2)
  exact param_mono (poly_add (ptimeParamIsPoly _ ht) (poly_const 1))
    (fun n => le_add_of_nonneg_left (h n).1)
    (fun n => by push_cast; exact add_le_add_left (h n).2 _)

theorem Data.complete (D : Data) (hf : ∀ n, D.F.t n = n) :
    ∃ (G : FunEns) (a : ℕ → ℕ) (s : ℕ → ℝ), PolyParam s ∧ IsFalseEntropyGen G a s := by
  obtain ⟨q,hq,h⟩ := majorant (poly_add D.poly_bits D.poly_out)
  have hb (n : ℕ) : D.bits n ≤ q n := (Nat.le_add_right ..).trans (h n)
  have hd (n : ℕ) : D.d (scale n) ≤ q n := (Nat.le_add_left ..).trans (h n)
  obtain ⟨G,hG,_,hGℓ,hg⟩ := D.gen q hq hb hd false
  obtain ⟨W,hW,_,hWℓ,hw⟩ := D.gen q hq hb hd true
  have h1 : PolyParam (fun _ => 1) :=
    param_mono (poly_const 1) (fun _ => le_rfl) (by simp)
  refine ⟨G,D.adv,fun _ => 1,h1,hG,entropyParam G D.adv hG,
    W,hW,hWℓ.trans hGℓ.symm,?_,?_⟩
  · rw [hGℓ, funext hg, funext hw]
    exact D.secure q hq hd
  obtain ⟨L,hL⟩ := D.hfe.2.2.2.2.2.2
  refine ⟨L,fun n hn _ => ?_⟩
  dsimp only
  rw [hGℓ,hg,hw,D.ent_image hf q hd,D.ent_image hf q hd]
  have hp := scale_pos n
  have hs := hL (scale n) (hn.trans ((Nat.le_succ _).trans (scale_ge n))) hp
  have hr : (1 : ℝ) ≤ scale n := Nat.one_le_cast.mpr hp
  apply le_trans _ hs
  change D.ent false (scale n) + 1 ≤ D.ent false (scale n) + 10 * (scale n : ℝ)^2
  exact add_le_add_right (by nlinarith) _

end HILL.PRG.Realizes

open HILL.PRG HILL.PRG.Realizes
theorem solution (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0)) (k : ℕ → ℕ) (h hp : HashFamily)
    (hh : h.PTime) (hhp : hp.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (hFE : IsFalseEntropy64 F h hp k) :
    ∃ (G : FunEns) (a : ℕ → ℕ) (s : ℕ → ℝ), PolyParam s ∧ IsFalseEntropyGen G a s := by
  let D : Data := ⟨F,k,h,hp,hF,hFE.1,hh,hhp,hin,hout,hpin,hpout,hFE⟩
  exact D.complete hf
