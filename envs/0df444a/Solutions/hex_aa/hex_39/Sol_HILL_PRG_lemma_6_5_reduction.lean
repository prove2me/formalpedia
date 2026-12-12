-- Prove2me | solution 1 for HILL.PRG.lemma_6_5_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:42:53.931483+00:00
-- url     : https://prove2.me/submissions/9ecb8ba3-f549-4166-8ab4-0171b5ca541f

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
import Theorems.hex_c1.hex_ef.Thm_Turing_TM2ComputableInPolyTime_iterate_length
import Theorems.hex_b7.hex_5a.Thm_HILL_PRG_flat_conditional_leftover_hash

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

theorem R.hash {h : HashFamily} (hn : N i n) (hh : h.PTime)
    (hd : N i (fun a => h.outLen (n a))) (hx : R i x) (hy : R i y)
    (hxl : ∀ a, (x a).length = h.keyLen (n a))
    (hyl : ∀ a, (y a).length = h.inLen (n a)) :
    R i (fun a => h.eval (n a) (x a) (y a)) ∧
    ∀ a, (h.eval (n a) (x a) (y a)).length = h.outLen (n a) := by
  obtain ⟨M,hM,e⟩ := hh.2.2.2.2
  have he := fun a => e _ _ _ (mem_cube_iff_length.mpr (hxl a)) (mem_cube_iff_length.mpr (hyl a))
  exact ⟨((hn.encA hd (hx.append hy)).run hM).congr (fun a => (he a).1), fun a => (he a).2⟩

theorem R.eval {F : FunEns} (hn : N i n) (hF : F.PTime (fun _ => 0))
    (hx : R i x) (hxl : ∀ a, (x a).length = F.t (n a)) :
    R i (fun a => padTo (F.f 0 (n a) (x a)) (F.ℓ (n a))) := by
  obtain ⟨M,hM,e⟩ := hF.2.2.2
  have he := fun a => e _ _ (mem_cube_iff_length.mpr (hxl a))
  have hr : R i (fun a => F.f 0 (n a) (x a)) :=
    ((hn.encA (N.const i 0) hx).run hM).congr (fun a => (he a).1)
  exact hr.pad (hn.param hF.2.1) (fun a => (he a).2.le)

theorem index_len {m : ℕ} (j : Fin m) : (indexBits j).length = m := by
  simp only [indexBits, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem R.index_val {j : (a : α) → Fin (n a)} (h : R i (fun a => indexBits (j a))) :
    N i (fun a => (j a).val) :=
  (h.run unaryParameter_polytime).congr (by
    intro a
    simp only [indexBits, List.append_assoc, List.singleton_append, unaryParameter_replicate])

theorem makeRow (F : FunEns) (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0))
    (h : HashFamily) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hn : N i n) (hpos : ∀ a, 1 ≤ n a)
    (X : (a : α) → Fin (n a) → Bool) (J : (a : α) → Fin (n a))
    (K : (a : α) → Fin (h.keyLen (n a)) → Bool)
    (hX : R i (fun a => List.ofFn (X a))) (hJ : R i (fun a => indexBits (J a)))
    (hK : R i (fun a => List.ofFn (K a))) :
    R i (fun a =>
      let q := fPrime64 F h (n a) (X a) (J a) (K a)
      padTo q.1 (F.ℓ (n a)) ++ padTo q.2.1 (h.outLen (n a)) ++
      indexBits q.2.2.1 ++ padTo q.2.2.2 (h.keyLen (n a))) := by
  have hc := ((N.const i 2).mul hn).clog
  have hd : N i (fun a => h.outLen (n a)) :=
    (hn.add hc).congr (fun a => (hout _ (hpos a)).symm)
  have he := R.eval hn hF hX (fun a => by rw [List.length_ofFn,hf])
  obtain ⟨hr,hrl⟩ := R.hash hn hh hd hK hX (fun _ => List.length_ofFn)
    (fun a => by rw [List.length_ofFn,hin _ (hpos a)])
  have ht := hr.take (hJ.index_val.add hc) (fun a => by
    rw [hrl,hout _ (hpos a)]; exact Nat.add_le_add_right (J a).isLt.le _)
  have hp := ht.pad hd (fun a => by simp [hrl])
  have hkp := hK.pad (hn.keyLen hh hd) (fun a => by simp)
  exact ((he.append hp).append hJ).append hkp

abbrev Seed (k : ℕ → ℕ) (h hp : HashFamily) (n : ℕ) :=
  Seed64 n (k n) (h.keyLen n) (hp.keyLen n)

theorem split_seed (k : ℕ → ℕ) (h hp : HashFamily)
    (hk : N i (fun a => k (n a))) (hn : N i n)
    (hr : N i (fun a => h.keyLen (n a))) (hu : N i (fun a => hp.keyLen (n a)))
    (s : (a : α) → Seed k h hp (n a)) (tail : α → Bits)
    (hs : R i (fun a => encodeSeed64 (s a) ++ tail a)) :
    R i (fun a => join (fun j => List.ofFn ((s a).X j))) ∧
    R i (fun a => join (fun j => indexBits ((s a).I j))) ∧
    R i (fun a => join (fun j => List.ofFn ((s a).R j))) ∧
    R i (fun a => List.ofFn (s a).U) ∧
    R i (fun a => join (fun j => List.ofFn ((s a).Y j))) ∧ R i tail := by
  let X := fun a => join (fun j => List.ofFn ((s a).X j))
  let I := fun a => join (fun j => indexBits ((s a).I j))
  let K := fun a => join (fun j => List.ofFn ((s a).R j))
  let U := fun a => List.ofFn (s a).U
  let Y := fun a => join (fun j => List.ofFn ((s a).Y j))
  have he : R i (fun a => X a ++ (I a ++ (K a ++ (U a ++ (Y a ++ tail a))))) :=
    hs.congr (by intro a; simp only [encodeSeed64, List.append_assoc, X,I,K,U,Y,join,indexBits])
  obtain ⟨h1,h2⟩ := he.split (hk.mul hn) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨h3,h4⟩ := h2.split (hk.mul hn) (fun _ => join_len _ (fun _ => index_len _))
  obtain ⟨h5,h6⟩ := h4.split (hk.mul hr) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨h7,h8⟩ := h6.split hu (fun _ => List.length_ofFn)
  exact ⟨h1,h3,h5,h7,h8.split (hk.mul hn) (fun _ => join_len _ (fun _ => List.length_ofFn))⟩

def rowsOut (F : FunEns) (k : ℕ → ℕ) (h hp : HashFamily)
    (m : ℕ) (s : Seed k h hp m) (w : Bits) : Bits :=
  padTo w (hp.outLen m) ++
  join (fun j =>
    let q := fPrime64 F h m (s.X j) (s.I j) (s.R j)
    padTo q.1 (F.ℓ m) ++ padTo q.2.1 (h.outLen m) ++
      indexBits q.2.2.1 ++ padTo q.2.2.2 (h.keyLen m)) ++
  padTo (List.ofFn s.U) (hp.keyLen m) ++ join (fun j => List.ofFn (s.Y j))

def firstD (k : ℕ → ℕ) (h hp : HashFamily)
    (m : ℕ) (s : Seed k h hp m) : Bits :=
  hp.eval m (List.ofFn s.U)
    (List.ofFn (fun j : Fin (k m) => HILL.PRG.ip (List.ofFn (s.X j)) (List.ofFn (s.Y j))))

theorem positive (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0)) (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (h hp : HashFamily) (hh : h.PTime) (hhp : hp.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (hpos : ∀ a, 1 ≤ n a)
    (s : (a : α) → Seed k h hp (n a)) (tail : α → Bits)
    (ht : ∀ a, (tail a).length ≤ m64 F k (n a))
    (he : R i (fun a => encAdvice (n a) (m64 F k (n a)) (encodeSeed64 (s a) ++ tail a))) :
    R i (fun a => rowsOut F k h hp (n a) (s a) (firstD k h hp (n a) (s a))) ∧
    R i (fun a => rowsOut F k h hp (n a) (s a) (tail a)) := by
  have hn : N i n := he.first
  have hm : N i (fun a => hp.outLen (n a)) :=
    he.rest.first.congr (fun a => (hpout _ (hpos a)).symm)
  have hd : N i (fun a => h.outLen (n a)) :=
    (hn.add ((N.const i 2).mul hn).clog).congr (fun a => (hout _ (hpos a)).symm)
  have hK := hn.keyLen hh hd
  have hU := hn.keyLen hhp hm
  have hk := hn.param hkpt
  obtain ⟨hx,hj,hr,hu,hy,htail⟩ := split_seed k h hp hk hn hK hU s tail he.rest.rest
  have hx' := hx.chunk hn (fun _ _ => List.length_ofFn)
  have hj' := hj.chunk hn (fun _ _ => index_len _)
  have hr' := hr.chunk hK (fun _ _ => List.length_ofFn)
  have hy' := hy.chunk hn (fun _ _ => List.length_ofFn)
  let K := fun a => k (n a)
  have hn' := hn.lift K
  have row := makeRow F hf hF h hh hin hout hn' (fun a => hpos a.1)
    (fun a => (s a.1).X a.2) (fun a => (s a.1).I a.2) (fun a => (s a.1).R a.2) hx' hj' hr'
  have rows := R.flat (f := fun a j =>
    let q := fPrime64 F h (n a) ((s a).X j) ((s a).I j) ((s a).R j)
    padTo q.1 (F.ℓ (n a)) ++ padTo q.2.1 (h.outLen (n a)) ++
      indexBits q.2.2.1 ++ padTo q.2.2.2 (h.keyLen (n a))) hk row
  have hips := R.ofFn (f := fun a j =>
    HILL.PRG.ip (List.ofFn ((s a).X j)) (List.ofFn ((s a).Y j))) hk (R.ip hn' hx' hy')
  obtain ⟨hhash,hlen⟩ := R.hash hn hhp hm hu hips (fun _ => List.length_ofFn)
    (fun a => by rw [List.length_ofFn, hpin _ (hpos a)])
  have hup := hu.pad hU (fun a => by simp)
  have houtD := hhash.pad hm (fun a => (hlen a).le)
  have houtE := htail.pad hm (fun a => by rw [hpout _ (hpos a)]; exact ht a)
  exact ⟨((houtD.append rows).append hup).append hy,
    ((houtE.append rows).append hup).append hy⟩

theorem seed_zero {q r u : ℕ} (s : Seed64 0 q r u) :
    encodeSeed64 s = List.ofFn s.U := by
  have he : q = 0 := Nat.eq_zero_of_not_pos (fun h => Fin.elim0 (s.I ⟨0,h⟩))
  subst q
  simp [encodeSeed64]

theorem seed_zero_injective {q r u : ℕ} :
    Function.Injective (@encodeSeed64 0 q r u) := by
  intro s t he
  rw [seed_zero,seed_zero] at he
  have hu := List.ofFn_injective he
  have hq : q = 0 := Nat.eq_zero_of_not_pos (fun h => Fin.elim0 (s.I ⟨0,h⟩))
  subst q
  cases s with
  | mk x j r' u' y =>
    cases t with
    | mk xx jj rr uu yy =>
      change u' = uu at hu
      subst uu
      congr 1 <;> funext a <;> exact Fin.elim0 a

/-- Extend a uniform positive-parameter evaluator by a finite table at zero.
Hash domain and range compatibility were imposed only at positive parameters. -/
theorem addZero {S : ℕ → Type} (a : ℕ → ℕ)
    (w o : (m : ℕ) → S m → Bits) (d : ℕ)
    (h0 : ∀ s, (w 0 s).length = d) (hi : Function.Injective (w 0))
    (hpos : R (fun p : {p : Σ m, S m // p.1 ≠ 0} => encAdvice p.val.1 (a p.val.1)
        (w p.val.1 p.val.2)) (fun p => o p.val.1 p.val.2)) :
    ∃ M : Bits → Bits, PolyTimeComputable M ∧
      ∀ m s, M (encAdvice m (a m) (w m s)) = o m s := by
  let input := fun p : Σ m, S m => encAdvice p.1 (a p.1) (w p.1 p.2)
  have hn : N input Sigma.fst :=
    ((R.input input).run unaryParameter_polytime).congr (fun p => unaryParameter_encAdvice _ _ _)
  have rz := R.finite (i := w 0) (o 0) d h0 hi
  obtain ⟨M,hM,he⟩ := rz
  have rz' : R (fun p : {p : Σ m, S m // p.1 = 0} => input p.val)
      (fun p => o p.val.1 p.val.2) := by
    refine (((R.input _).run (splitAdviceHeader_polytime false)).run hM).congr ?_
    rintro ⟨⟨m,s⟩,hm⟩
    change m = 0 at hm
    subst m
    simpa only [input, splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false] using he s
  have hr : R input (fun p => o p.1 p.2) := R.cases hn.eq_zero rz' hpos
  obtain ⟨A,hA,h⟩ := hr
  exact ⟨A,hA,fun m s => h ⟨m,s⟩⟩

end HILL.PRG.Realizes
namespace HILL.PRG.Stage
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 650000

abbrev Hist (X : Type) (k : ℕ) := Fin k → Bool × X
abbrev Env (X V : Type) (k : ℕ) := (Fin k → X) × (Fin k → Bool) × V
abbrev Tape (X V : Type) (k t r : ℕ) :=
  Fin t × (Fin t → X) × (Fin t → Fin r → Env X V k)

structure Game (X V : Type) (k : ℕ) where
  row : X → Bool → Bits
  bit : X → Bool
  test : (Fin k → Bits) → V → Bool

variable {X V : Type} {k t r : ℕ}

def rows (G : Game X V k) (j : ℕ) (h : Hist X k) (w : Env X V k) (i : Fin k) : Bits :=
  if i.val < j then
    G.row (h i).2 (if (h i).1 then w.2.1 i else G.bit (h i).2)
  else G.row (w.1 i) (G.bit (w.1 i))

def play (G : Game X V k) (j : ℕ) (h : Hist X k) (w : Env X V k) : Bool :=
  G.test (rows G j h w) w.2.2

def probe (G : Game X V k) (j : Fin k) (h : Hist X k) (y : Bits) (w : Env X V k) : Bool :=
  G.test (Function.update (rows G j.val h w) j y) w.2.2

def score (G : Game X V k) (j : Fin k) (h : Hist X k) (c : Bool) (x : X)
    (w : Env X V k) : Bool :=
  play G (j.val+1) (Function.update h j (c,x)) w

def count (f : Fin r → Bool) : ℕ := ∑ i, (f i).toNat

noncomputable def best [NeZero t] (s : Fin t → ℕ) : Fin t :=
  (univ.filter fun i => ∀ j, s j ≤ s i).min' (by
    obtain ⟨i,_,hi⟩ := exists_max_image univ s univ_nonempty
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun j => hi j (mem_univ _)⟩⟩)

lemma best_iff [NeZero t] (s : Fin t → ℕ) (i : Fin t) :
    i = best s ↔ (∀ j, s j ≤ s i) ∧ ∀ j, (∀ u, s u ≤ s j) → i ≤ j := by
  have hm : best s ∈ univ.filter (fun i => ∀ j, s j ≤ s i) := min'_mem .. 
  have hlo : ∀ j, (∀ u, s u ≤ s j) → best s ≤ j :=
    fun j h => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  constructor
  · rintro rfl
    exact ⟨(mem_filter.mp hm).2,hlo⟩
  · rintro ⟨ha,hb⟩
    exact le_antisymm (hb _ (mem_filter.mp hm).2) (hlo _ ha)

noncomputable def pick [NeZero t] (f : X → Env X V k → Bool) (x : Fin t → X)
    (w : Fin t → Fin r → Env X V k) : Fin t :=
  best (fun i => count (fun a => f (x i) (w i a)))

def mark (u : ℕ) (z : Fin t) : Bool := decide (z.val < u)

noncomputable def step [NeZero t] (G : Game X V k) (u : ℕ) (j : Fin k)
    (h : Hist X k) (z : Tape X V k t r) : Hist X k :=
  let c := mark u z.1
  Function.update h j (c, z.2.1 (pick (score G j h c) z.2.1 z.2.2))

noncomputable def path [NeZero t] (G : Game X V k) (u : ℕ) (init : X)
    (z : Fin k → Tape X V k t r) : ℕ → Hist X k
  | 0 => fun _ => (false, init)
  | j+1 => if hj : j < k then step G u ⟨j,hj⟩ (path G u init z j) (z ⟨j,hj⟩)
    else path G u init z j

def val (b : Bool) : ℝ := (b.toNat : ℝ)
lemma val_bounds (b : Bool) : 0 ≤ val b ∧ val b ≤ 1 := by cases b <;> simp [val]

variable [Fintype X] [Fintype V]
noncomputable def pot (G : Game X V k) (j : ℕ) (h : Hist X k) :=
  𝔼 w, val (play G j h w)

noncomputable def quality (G : Game X V k) (j : Fin k) (h : Hist X k) (c : Bool) (x : X) :=
  𝔼 w, val (score G j h c x w)

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

private lemma sm_coord {X : Type} [Fintype X] [Nonempty X] {t : ℕ}
    (i : Fin t) (f : X → ℝ) : (𝔼 x : Fin t → X, f (x i)) = 𝔼 z, f z := by
  classical
  let e := Equiv.piSplitAt i (fun _ => X)
  rw [Fintype.expect_equiv e (fun x => f (x i)) (fun z => f z.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

private lemma sm_cross {X : Type} [Fintype X] [Nonempty X] {t : ℕ}
    (i j : Fin t) (hne : i ≠ j) (g : X → ℝ) (hg : (𝔼 z, g z) = 0) :
    (𝔼 x : Fin t → X, g (x i) * g (x j)) = 0 := by
  classical
  let e := Equiv.piSplitAt i (fun _ => X)
  rw [Fintype.expect_equiv e (fun x => g (x i) * g (x j)) (fun z => g z.1 * g (z.2 ⟨j,hne.symm⟩)) (fun _ => rfl),
    ← univ_product_univ, expect_product, expect_comm]
  simp only [← expect_mul, hg, zero_mul, Fintype.expect_const]

private lemma sm_square {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, (f x - (𝔼 z, f z))^2) =
      (𝔼 x, (f x)^2) - (𝔼 z, f z)^2 := by
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,
    Fintype.expect_const,← expect_mul,← mul_expect]
  ring

private lemma sm_variance {X : Type} [Fintype X] [Nonempty X] {t : ℕ}
    (ht : 0 < t) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (𝔼 x : Fin t → X, |(𝔼 i, f (x i)) - (𝔼 z, f z)|) ≤ 1 / Real.sqrt t := by
  classical
  let : NeZero t := ⟨ht.ne'⟩
  let g := fun z => f z - (𝔼 z, f z)
  have hg : (𝔼 z, g z) = 0 := by simp [g, expect_sub_distrib]
  have hsg : (𝔼 z, g z ^ 2) ≤ 1 := by
    unfold g
    rw [sm_square]
    apply le_trans (sub_le_self _ (sq_nonneg _))
    exact expect_le univ_nonempty (fun z _ =>
      by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf z) 2)
  have hpair (i j : Fin t) :
      (𝔼 x : Fin t → X, g (x i) * g (x j)) ≤ if i = j then (1:ℝ) else 0 := by
    split
    · next h =>
      subst j
      rw [sm_coord i (fun z => g z * g z)]
      simpa [sq] using hsg
    · next h => exact (sm_cross i j h _ hg).le
  have hvar : (𝔼 x : Fin t → X, ((𝔼 i, f (x i)) - (𝔼 z, f z))^2) ≤ 1 / t := by
    have he (x : Fin t → X) : (𝔼 i, f (x i)) - (𝔼 z, f z) = (𝔼 i, g (x i)) := by
      rw [show (𝔼 i, g (x i)) = (𝔼 i, f (x i)) - (𝔼 _ : Fin t, 𝔼 z, f z)
        from expect_sub_distrib .., Fintype.expect_const]
    simp only [he, sq, expect_mul_expect]
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro i _
    rw [expect_comm]
    refine (expect_le_expect (fun j _ => hpair i j)).trans ?_
    simp
  have hsq := sm_square (fun x : Fin t → X => |(𝔼 i, f (x i)) - (𝔼 z, f z)|)
  have hpos := expect_nonneg (s := univ)
    (f := fun x : Fin t → X => (|(𝔼 i, f (x i)) - (𝔼 z, f z)| -
      (𝔼 y : Fin t → X, |(𝔼 i, f (y i)) - (𝔼 z, f z)|))^2)
    (fun _ _ => sq_nonneg _)
  rw [hsq] at hpos
  simp only [sq_abs] at hpos
  apply (sq_le_sq₀ (expect_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).mp
  rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  exact (sub_nonneg.mp hpos).trans hvar

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

theorem sampled_max {X Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Nonempty Ω]
    {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (f : X → Ω → ℝ) (hf : ∀ x w, |f x w| ≤ 1)
    (pick : (Fin t → X) → (Fin t → Fin r → Ω) → Fin t)
    (hbest : ∀ (x : Fin t → X) (w : Fin t → Fin r → Ω) i, (𝔼 a, f (x i) (w i a)) ≤ 𝔼 a, f (x (pick x w)) (w (pick x w) a))
    (S : X → Prop) [DecidablePred S] :
    (𝔼 x, if S x then (𝔼 w, f x w) else 0) ≤
      (𝔼 x : X, if S x then (1:ℝ) else 0) *
      (𝔼 x : Fin t → X, 𝔼 w : Fin t → Fin r → Ω, 𝔼 a, f (x (pick x w)) a) +
        2 / Real.sqrt t + 2 * (t:ℝ) / Real.sqrt r := by
  classical
  let _ : NeZero t := ⟨ht.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  let v := fun z => 𝔼 w, f z w
  let s := fun z => if S z then (1:ℝ) else 0
  let p := 𝔼 z, s z
  let freq := fun x : Fin t → X => 𝔼 i, s (x i)
  let T := fun x : Fin t → X => 𝔼 i, s (x i) * v (x i)
  let est := fun (x : Fin t → X) (w : Fin t → Fin r → Ω) i => 𝔼 a, f (x i) (w i a)
  let err := fun x w => ∑ i, |est x w i - v (x i)|
  let val := fun (x : Fin t → X) w => v (x (pick x w))
  have hv (z) : |v z| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨le_expect univ_nonempty (fun w _ => (abs_le.mp (hf z w)).1),
      expect_le univ_nonempty (fun w _ => (abs_le.mp (hf z w)).2)⟩
  have herr (x) : (𝔼 w, err x w) ≤ (t : ℝ) / Real.sqrt r := by
    unfold err
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _i : Fin t, 1 / Real.sqrt r := by
        apply sum_le_sum
        intro i _
        rw [sm_coord i (fun z : Fin r → Ω => |(𝔼 a, f (x i) (z a)) - v (x i)|)]
        exact sm_variance hr _ (hf (x i))
      _ = _ := by simp [div_eq_mul_inv]
  have hpoint (x w) :
      T x ≤ p * val x w + |freq x - p| + 2 * err x w := by
    have hd (i) : |est x w i - v (x i)| ≤ err x w :=
      single_le_sum (f := fun j => |est x w j - v (x j)|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have hp : T x ≤ freq x * val x w + 2 * err x w := by
      unfold T freq
      rw [expect_mul, ← Fintype.expect_const (ι := Fin t) (2 * err x w), ← expect_add_distrib]
      apply expect_le_expect
      intro i _
      dsimp only [s]
      split
      · have h1 := (abs_le.mp (hd i)).1
        have h2 := (abs_le.mp (hd (pick x w))).2
        have h3 : est x w i ≤ est x w (pick x w) := hbest x w i
        dsimp only [val]
        linarith
      · have := (abs_nonneg _).trans (hd i)
        linarith
    have he : (freq x - p) * val x w ≤ |freq x - p| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv _)
    linarith
  have havg (x) :
      T x ≤ p * (𝔼 w, val x w) + |freq x - p| + 2 * t / Real.sqrt r := by
    have h := le_expect (s := univ) univ_nonempty (fun w _ => hpoint x w)
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const, ← mul_expect] at h
    rw [mul_div_assoc]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (herr x) (by norm_num)))
  have hS := sm_variance ht s (by intro z; unfold s; split <;> simp)
  have hT : (𝔼 x, T x) = (𝔼 z, if S z then (𝔼 w, f z w) else 0) := by
    unfold T
    rw [expect_comm]
    have he (i : Fin t) := sm_coord i (fun z => s z * v z)
    simp only [he, Fintype.expect_const]
    simp [s,v]
  rw [← hT]
  apply (expect_le_expect (fun x _ => havg x)).trans
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const]
  change p * (𝔼 x, 𝔼 w, val x w) + (𝔼 x, |freq x - p|) + _ ≤
    p * (𝔼 x, 𝔼 w, val x w) + _ + _
  have hFreq : (𝔼 x, |freq x - p|) ≤ 1 / Real.sqrt t := hS
  exact add_le_add (add_le_add le_rfl (hFreq.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))) le_rfl

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 850000
variable {X V : Type} {k t r : ℕ} [Fintype X] [Fintype V] [Nonempty X] [Nonempty V]

lemma swap_coord {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (read : β → α) (write : β → α → β) (f : β → ℝ)
    (h1 : ∀ b a, read (write b a) = a)
    (h2 : ∀ b a, write (write b a) (read b) = b) :
    (𝔼 b, f b) = 𝔼 a, 𝔼 b, f (write b a) := by
  let op : α × β → α × β := fun p => (read p.2, write p.2 p.1)
  have he : Function.Involutive op := by intro p; simp [op, h1, h2]
  have h := Fintype.expect_equiv (show α × β ≃ α × β from ⟨op,op,he,he⟩)
    (fun p => f (write p.2 p.1)) (fun p => f p.2) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at h
  simp only [Fintype.expect_const] at h
  exact h.symm

lemma quality_probe (G : Game X V k) (j : Fin k) (h : Hist X k) (c : Bool) (x : X) :
    quality G j h c x = 𝔼 b, 𝔼 w, val (probe G j h (G.row x (if c then b else G.bit x)) w) := by
  unfold quality
  rw [swap_coord (fun w : Env X V k => w.2.1 j)
    (fun w b => (w.1, Function.update w.2.1 j b, w.2.2)) _ (by simp) (by simp)]
  apply expect_congr rfl
  intro b _
  apply expect_congr rfl
  intro w _
  unfold score play probe
  congr 2
  funext i
  by_cases he : i = j
  · subst i; simp [rows]
  · have hl : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp only [Function.update_of_ne he, rows, hl]

lemma pot_eq (G : Game X V k) (j : Fin k) (h : Hist X k) :
    pot G j.val h = 𝔼 x, quality G j h false x := by
  unfold pot
  rw [swap_coord (fun w : Env X V k => w.1 j)
    (fun w x => (Function.update w.1 j x, w.2)) _ (by simp) (by simp)]
  apply expect_congr rfl
  intro x _
  unfold quality
  apply expect_congr rfl
  intro w _
  unfold score play
  congr 2
  funext i
  by_cases he : i = j
  · subst i; simp [rows]
  · have hl : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp only [Function.update_of_ne he, rows, hl]

noncomputable def err (t r : ℕ) := 2 / Real.sqrt t + 2 * (t:ℝ) / Real.sqrt r

variable [NeZero t] [NeZero r]

noncomputable def chosen (t r : ℕ) [NeZero t] (G : Game X V k) (j : Fin k) (h : Hist X k) (c : Bool) :=
  𝔼 x : Fin t → X, 𝔼 w : Fin t → Fin r → Env X V k,
    quality G j h c (x (pick (score G j h c) x w))

lemma greedy (G : Game X V k) (j : Fin k) (h : Hist X k) (c : Bool)
    (S : X → Prop) [DecidablePred S] :
    (𝔼 x, if S x then quality G j h c x else 0) ≤
      (𝔼 x, if S x then (1:ℝ) else 0) * chosen t r G j h c + err t r := by
  have hf (x : X) (w : Env X V k) : |val (score G j h c x w)| ≤ 1 := by
    rw [abs_of_nonneg (val_bounds _).1]
    exact (val_bounds _).2
  have hp (x : Fin t → X) (w : Fin t → Fin r → Env X V k) (i : Fin t) :
      (𝔼 a, val (score G j h c (x i) (w i a))) ≤
      𝔼 a, val (score G j h c (x (pick (score G j h c) x w)) (w (pick (score G j h c) x w) a)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [val, ← Nat.cast_sum]
    apply Nat.cast_le.mpr
    exact ((best_iff (fun u => count (fun a => score G j h c (x u) (w u a))) _).mp rfl).1 i
  simpa only [err, add_assoc, chosen, quality] using sampled_max (NeZero.pos t) (NeZero.pos r)
    _ hf (pick (score G j h c)) hp S

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 900000

variable {X V : Type} {k t r : ℕ} [Fintype X] [Fintype V] [Nonempty X] [Nonempty V]

noncomputable def mass (S : X → Prop) := 𝔼 x, if S x then (1:ℝ) else 0

lemma mean_bounds {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ (𝔼 x, f x) ∧ (𝔼 x, f x) ≤ 1 := by
  constructor
  · exact expect_nonneg (fun x _ => (h x).1)
  · exact (expect_le_expect (fun x _ => (h x).2)).trans_eq (Fintype.expect_const _)

lemma mass_bounds (S : X → Prop) : 0 ≤ mass S ∧ mass S ≤ 1 :=
  mean_bounds (by intro x; split <;> simp)

lemma mark_mean (t u : ℕ) [NeZero t] (hu : u ≤ t) (f : Bool → ℝ) :
    (𝔼 z : Fin t, f (mark u z)) = (u:ℝ)/t * f true + (1 - (u:ℝ)/t) * f false := by
  have hc : (univ.filter fun i : Fin t => i.val < u).card = u := by
    have e : (univ.filter fun i : Fin t => i.val < u) =
        univ.image (fun i : Fin u => (⟨i.val, i.isLt.trans_le hu⟩ : Fin t)) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.isLt⟩
    rw [e, card_image_of_injective _ (by intro a b hab; exact Fin.ext (congrArg (@Fin.val t) hab)),
      card_univ,Fintype.card_fin]
  have he (z : Fin t) : f (mark u z) =
      (if z.val < u then f true - f false else 0) + f false := by
    unfold mark
    by_cases h : z.val < u <;> simp [h]
  simp only [he, expect_add_distrib, Fintype.expect_const]
  simp only [Fintype.expect_eq_sum_div_card,
    ← sum_filter, sum_const, hc, nsmul_eq_mul, Fintype.card_fin]
  ring

variable [NeZero t] [NeZero r]

lemma chosen_bounds (G : Game X V k) (j : Fin k) (h : Hist X k) (c : Bool) :
    0 ≤ chosen t r G j h c ∧ chosen t r G j h c ≤ 1 :=
  mean_bounds (fun _ => mean_bounds (fun _ => mean_bounds (fun _ => val_bounds _)))

noncomputable def gap (G : Game X V k) (S : X → Prop) (j : Fin k) (h : Hist X k) :=
  𝔼 x, if S x then quality G j h false x - quality G j h true x else 0

lemma one_step (G : Game X V k) (S : X → Prop) (u : ℕ) (hu : u ≤ t)
    (hq : |mass S - (u:ℝ)/t| ≤ 1 / (t:ℝ))
    (j : Fin k) (h : Hist X k) :
    pot G j.val h ≤ (𝔼 z : Tape X V k t r, pot G (j.val+1) (step G u j h z)) +
      gap G S j h + (2 * err t r + 1 / t) := by
  have h0 := greedy (t:=t) (r:=r) G j h false (fun x => ¬ S x)
  have h1 := greedy (t:=t) (r:=r) G j h true S
  have hS : (𝔼 x, if ¬ S x then (1:ℝ) else 0) = 1 - mass S := by
    have he (x) : (if ¬ S x then (1:ℝ) else 0) = 1 - if S x then 1 else 0 := by
      by_cases h : S x <;> simp [h]
    simp only [he, expect_sub_distrib, Fintype.expect_const,mass]
  rw [hS] at h0
  change _ ≤ mass S * _ + _ at h1
  have he : pot G j.val h = gap G S j h +
      (𝔼 x, if S x then quality G j h true x else 0) +
      (𝔼 x, if ¬ S x then quality G j h false x else 0) := by
    rw [pot_eq]
    unfold gap
    rw [← expect_add_distrib, ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    by_cases hx : S x <;> simp [hx]
  have ht' : (𝔼 z : Tape X V k t r, pot G (j.val+1) (step G u j h z)) =
      (u:ℝ)/t * chosen t r G j h true + (1 - (u:ℝ)/t) * chosen t r G j h false := by
    rw [← mark_mean _ _ hu (chosen t r G j h)]
    rw [← univ_product_univ, expect_product]
    apply expect_congr rfl
    intro z _
    rw [← univ_product_univ, expect_product]
    rfl
  obtain ⟨ha,hb⟩ := chosen_bounds (t:=t) (r:=r) G j h true
  obtain ⟨hc,hd⟩ := chosen_bounds (t:=t) (r:=r) G j h false
  have hq' : (mass S - (u:ℝ)/t) * (chosen t r G j h true - chosen t r G j h false) ≤ 1/(t:ℝ) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans hq)
  linarith only [he,ht',h0,h1,hq']

end HILL.PRG.Stage
set_option synthInstance.maxSize 4096
namespace HILL.PRG.Stage
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 900000
variable {X V : Type} {k t r : ℕ} [NeZero t]

lemma past (G : Game X V k) (u : ℕ) (x : X) (z : Fin k → Tape X V k t r)
    (i : Fin k) (w : Tape X V k t r) (j : ℕ) (hj : j ≤ i.val) :
    path G u x (Function.update z i w) j = path G u x z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < k := by omega
    have hne : (⟨j,h⟩ : Fin k) ≠ i := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp only [path, dif_pos h, ih (by omega), Function.update_of_ne hne]

lemma marked (G : Game X V k) (u : ℕ) (x : X) (z : Fin k → Tape X V k t r)
    (i : Fin k) (j : ℕ) (hj : i.val < j) :
    (path G u x z j i).1 = mark u (z i).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [path]
    split_ifs with h
    · by_cases e : i = ⟨j,h⟩
      · subst i; simp [step]
      · simp only [step, Function.update_of_ne e]
        apply ih; have hne : i.val ≠ j := fun e1 => e (Fin.ext e1); omega
    · apply ih; omega

variable [Fintype X] [Fintype V] [Nonempty X] [Nonempty V] [NeZero r]

noncomputable def avgGap (t r : ℕ) [NeZero t] (G : Game X V k) (S : X → Prop)
    (u : ℕ) (x : X) (j : Fin k) :=
  𝔼 z : Fin k → Tape X V k t r, gap G S j (path G u x z j.val)

noncomputable def drift (t r : ℕ) [NeZero t] (G : Game X V k)
    (u : ℕ) (x : X) (j : ℕ) :=
  𝔼 z : Fin k → Tape X V k t r, pot G j (path G u x z j)

lemma drift_step (G : Game X V k) (S : X → Prop) (u : ℕ) (hu : u ≤ t)
    (hq : |mass S - (u:ℝ)/t| ≤ 1 / (t:ℝ)) (x : X) (j : Fin k) :
    drift t r G u x j.val ≤ drift t r G u x (j.val+1) +
      avgGap t r G S u x j + (2 * err t r + 1 / t) := by
  have he : drift t r G u x (j.val+1) =
      𝔼 z : Fin k → Tape X V k t r, 𝔼 w : Tape X V k t r, pot G (j.val+1) (step G u j (path G u x z j.val) w) := by
    unfold drift
    rw [swap_coord (fun z : Fin k → Tape X V k t r => z j)
      (fun z w => Function.update z j w) _ (by simp) (by simp), expect_comm]
    apply expect_congr rfl
    intro z _
    apply expect_congr rfl
    intro w _
    simp only [path, dif_pos j.isLt, past _ _ _ _ _ _ _ le_rfl, Function.update_self]
  rw [he]
  unfold drift avgGap
  have h := expect_le_expect (s := univ) (fun z (_ : z ∈ (univ : Finset (Fin k → Tape X V k t r))) =>
    one_step (r:=r) G S u hu hq j (path G u x z j.val))
  simpa only [expect_add_distrib, Fintype.expect_const] using h

lemma telescope (G : Game X V k) (S : X → Prop) (u : ℕ) (hu : u ≤ t)
    (hq : |mass S - (u:ℝ)/t| ≤ 1 / (t:ℝ)) (x : X) (hk : 0 < k) :
    ∃ j : Fin k, drift t r G u x 0 ≤ drift t r G u x k +
      k * (avgGap t r G S u x j + (2 * err t r + 1 / t)) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (avgGap t r G S u x) univ_nonempty
  refine ⟨j,?_⟩
  suffices ∀ i ≤ k, drift t r G u x 0 ≤ drift t r G u x i +
      i * (avgGap t r G S u x j + (2 * err t r + 1 / t)) from this k le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h := drift_step (r:=r) G S u hu hq x ⟨i,hi⟩
    have h' := hj ⟨i,hi⟩ (mem_univ _)
    specialize ih (by omega)
    push_cast
    dsimp only at h h'
    linarith only [h,h',ih]
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes

structure Wire (X : Type) where
  len : ℕ
  code : X → Bits
  size : ∀ x, (code x).length = len

variable {X Y V : Type} {k t r : ℕ}

def bw : Wire Bool := ⟨1, fun b => [b], fun _ => rfl⟩

def Wire.prod (a : Wire X) (b : Wire Y) : Wire (X × Y) :=
  ⟨a.len + b.len, fun p => a.code p.1 ++ b.code p.2, by simp [a.size,b.size]⟩

def Wire.vec (a : Wire X) (d : ℕ) : Wire (Fin d → X) :=
  ⟨d * a.len, fun f => join (fun i => a.code (f i)), fun f => join_len _ (fun _ => a.size _)⟩

def envWire (a : Wire X) (b : Wire V) (k : ℕ) : Wire (Env X V k) :=
  (a.vec k).prod ((bw.vec k).prod b)

def finWire (t : ℕ) : Wire (Fin t) := ⟨t, indexBits, index_len⟩

def tapeWire (a : Wire X) (b : Wire V) (k t r : ℕ) : Wire (Tape X V k t r) :=
  (finWire t).prod ((a.vec t).prod (((envWire a b k).vec r).vec t))

def feed (i y : Bits) := enc i.length (i ++ y)

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes

abbrev Vec (n : ℕ) := Fin n → Bool
abbrev Sample (n r : ℕ) := Vec n × Fin n × Vec r × Vec n
abbrev Aux (u m c : ℕ) := Bool × Vec u × Vec m × Vec c

def dataWire (n r : ℕ) : Wire (Sample n r) :=
  (bw.vec n).prod ((finWire n).prod ((bw.vec r).prod (bw.vec n)))

def auxWire (u m c : ℕ) : Wire (Aux u m c) :=
  bw.prod ((bw.vec u).prod ((bw.vec m).prod (bw.vec c)))

def sampleRow (F : FunEns) (h : HashFamily) (n : ℕ) (x : Sample n (h.keyLen n)) (b : Bool) :=
  padTo (F.f 0 n (List.ofFn x.1)) (F.ℓ n) ++
    padTo ((h.eval n (List.ofFn x.2.2.1) (List.ofFn x.1)).take
      (x.2.1.val + Nat.clog 2 (2*n))) (h.outLen n) ++
    indexBits x.2.1 ++ List.ofFn x.2.2.1 ++ b :: List.ofFn x.2.2.2

def sampleBit {n r : ℕ} (x : Sample n r) := ip (List.ofFn x.1) (List.ofFn x.2.2.2)
def preLen (F : FunEns) (h : HashFamily) (n : ℕ) :=
  F.ℓ n + h.outLen n + n + h.keyLen n
def rowLen (F : FunEns) (h : HashFamily) (n : ℕ) := preLen F h n + 1 + n

def world (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ) (flip : Bool) :
    Game (Sample n (h.keyLen n)) (Aux (hp.keyLen n) m (A.coins n)) k where
  row := sampleRow F h n
  bit := sampleBit
  test f v :=
    let d := preLen F h n
    let key := List.ofFn v.2.1
    let bits := List.ofFn (fun i => (f i).getD d false)
    let z := if v.1 then hp.eval n key bits else List.ofFn v.2.2.1
    let out := padTo z (hp.outLen n) ++ join (fun i => (f i).take d) ++
      padTo key (hp.keyLen n) ++ join (fun i => (f i).drop (d+1))
    let ok := A.run (encAdvice n m (out ++ List.ofFn v.2.2.2)) == [true]
    (ok == v.1) ^^ flip

def hidden (F : FunEns) (n r : ℕ) (x : Sample n r) : Prop :=
  (List.ofFn x.1, x.2.1) ∈ T64 F n

end HILL.PRG.Stage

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

set_option maxHeartbeats 1800000
open WordCodecs

/-- Extend a length-preserving transition on a restricted domain to a total
length-preserving TM2 transition. The copy appended before truncation is
discarded on every valid input. -/
theorem R.fixed {α : Type} {i x : α → Bits} (h : R i x)
    (hl : ∀ a, (x a).length = (i a).length) :
    ∃ g : Bits → Bits, PolyTimeComputable g ∧ (∀ w, (g w).length ≤ w.length) ∧
      ∀ a, g (i a) = x a := by
  obtain ⟨M,hM,he⟩ := h
  let g (w : Bits) := (M w ++ w).take w.length
  have hp : PolyTimeComputable g := by
    let I := id (α := Bits)
    have r := R.input I
    obtain ⟨Q,hQ,hq⟩ := ((r.run hM).append r).take r.len (fun a => by simp)
    exact (show Q = g from funext hq) ▸ hQ
  exact ⟨g,hp,fun w => by simp [g],fun a => by
    simp only [g,he]
    exact List.take_left' (hl a)⟩

/-- Iterate a state update a computed number of times, keeping the encoded
original input available at each step. A pair of unary counters with fixed
sum allows the entire configuration to have constant length during the run. -/
theorem R.iterate {α : Type} {i : α → Bits} {s : α → ℕ → Bits} {k : α → ℕ}
    (hk : N i k) (hs : R i (fun a => s a 0))
    (hlen : ∀ a j, (s a j).length = (s a 0).length)
    (ht : R (fun p : Σ a, Fin (k a) => enc p.2.val (i p.1 ++ s p.1 p.2.val))
      (fun p => s p.1 (p.2.val+1))) : R i (fun a => s a (k a)) := by
  let cfg (a : α) (j : ℕ) :=
    enc (min j (k a)) (enc (k a - j) (enc (i a).length (i a ++ s a (min j (k a)))))
  have init : R i (fun a => cfg a 0) := by
    have r := R.input i
    refine ((N.const i 0).enc (hk.enc (r.len.enc (r.append hs)))).congr ?_
    intro a
    simp only [cfg,Nat.zero_min,Nat.sub_zero]
  let input (p : α × ℕ) := cfg p.1 p.2
  let output (p : α × ℕ) := cfg p.1 (p.2+1)
  have hstep : R input output := by
    have hi : N input (fun p => min p.2 (k p.1)) := (R.input input).first
    have hj : N input (fun p => k p.1 - p.2) := (R.input input).rest.first
    apply R.cases (x := output) hj.eq_zero
    · refine (R.input _).congr ?_
      rintro ⟨⟨a,j⟩,hj⟩
      change k a - j = 0 at hj
      change cfg a j = cfg a (j+1)
      simp only [cfg,Nat.min_eq_right (show k a ≤ j by omega),
        Nat.min_eq_right (show k a ≤ j+1 by omega),hj,show k a - (j+1) = 0 by omega]
    · let B := {p : α × ℕ // ¬ k p.1 - p.2 = 0}
      let u := fun p : B => p.val.1
      let v := fun p : B => p.val.2
      have hv (p : B) : v p < k (u p) := Nat.lt_of_sub_ne_zero p.property
      let w := fun p : B =>
        enc (v p) (enc (k (u p) - v p) (enc (i (u p)).length (i (u p) ++ s (u p) (v p))))
      let d := fun p : B => input p.val
      have hw : R d w := (R.input d).congr (fun p => by
        change cfg (u p) (v p) = _
        simp only [cfg,w,Nat.min_eq_left (hv p).le])
      have hx := hw.rest.rest
      have hr := hx.rest
      have hy := ht.bind (fun p : B => ⟨u p,⟨v p,hv p⟩⟩) (hw.first.enc hr)
      have hz := hr.take hx.first (fun p => by simp)
      have hx' : R d (fun p => i (u p)) := hz.congr (fun _ => List.take_left)
      refine (((hw.first.add (N.const d 1)).enc
        ((hw.rest.first.sub (N.const d 1)).enc
          (hx.first.enc (hx'.append hy))))).congr ?_
      intro p
      change enc (v p + 1) (enc (k (u p) - v p - 1)
        (enc (i (u p)).length (i (u p) ++ s (u p) (v p+1)))) = cfg (u p) (v p+1)
      simp only [cfg,Nat.min_eq_left (hv p), Nat.sub_sub]
  have hsz (a : α) (j : ℕ) :
      (cfg a j).length = k a + 3 + (i a).length + (i a).length + (s a 0).length := by
    simp only [cfg,enc,List.length_append,List.length_cons,List.length_replicate,hlen]
    omega
  obtain ⟨g,hg,hgl,he⟩ := hstep.fixed (by
    intro p
    simp only [input,output,hsz])
  have hrun (a : α) (j : ℕ) : g^[j] (cfg a 0) = cfg a j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      exact he (a,j)
  obtain ⟨G⟩ := hg
  have hpt : PolyTimeComputable (fun x : Bits => g^[x.length] x) :=
    Turing.TM2ComputableInPolyTime.iterate_length G hgl
  have hf : R i (fun a => enc (k a) (enc 0 (enc (i a).length (i a ++ s a (k a))))) := by
    refine (init.run hpt).congr ?_
    intro a
    have hge : k a ≤ (cfg a 0).length := by rw [hsz]; omega
    rw [hrun]
    simp only [cfg,Nat.min_eq_right hge,Nat.sub_eq_zero_of_le hge]
  exact (hf.rest.rest.rest.drop (R.input i).len).congr (fun _ => List.drop_left)
end HILL.PRG.Realizes
namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

private theorem eh_mem (n : ℕ) (x : Fin n → Bool) : List.ofFn x ∈ cube n :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

private theorem eh_card (n : ℕ) : (cube n).card = 2 ^ n := by
  unfold cube Levin2003.cube
  rw [card_image_of_injective _ List.ofFn_injective]
  simp

private theorem eh_len (hp : HashFamily) (hu : hp.IsUniversal) (n : ℕ)
    (x : Bits) (hx : x ∈ cube (hp.inLen n)) (r : Fin (hp.keyLen n) → Bool) :
    hp.eval n (List.ofFn r) x ∈ cube (hp.outLen n) := by
  obtain ⟨M,hM,h⟩ := hu.1.2.2.2.2
  have he := (h n _ x (eh_mem _ r) hx).2
  generalize z : hp.eval n (List.ofFn r) x = y at *
  rw [← he]
  exact mem_image.mpr ⟨y.get,mem_univ _,List.ofFn_get y⟩

private lemma eh_coll (hp : HashFamily) (hu : hp.IsUniversal) (n : ℕ) (x y : Bits)
    (hx : x ∈ cube (hp.inLen n)) (hy : y ∈ cube (hp.inLen n)) (hne : x ≠ y) :
    ((cube (hp.outLen n)).card : ℝ) *
      ((univ.filter (fun r : Fin (hp.keyLen n) → Bool =>
        hp.eval n (List.ofFn r) x = hp.eval n (List.ofFn r) y)).card : ℝ) ≤
        (univ : Finset (Fin (hp.keyLen n) → Bool)).card := by
  let R := (univ : Finset (Fin (hp.keyLen n) → Bool))
  let Z := cube (hp.outLen n)
  let M := (Z.card : ℝ)
  let N := (R.card : ℝ)
  let H := fun (r : Fin (hp.keyLen n) → Bool) z => hp.eval n (List.ofFn r) z
  have hM : M = (2:ℝ)^(hp.outLen n) := by simp [M,Z,eh_card]
  have hN : N = (2:ℝ)^(hp.keyLen n) := by simp [N,R]
  have hm : 0 < M := by rw [hM]; positivity
  have hpairs (z : Bits) (hz : z ∈ Z) :
      (∑ r ∈ R, if H r x = z ∧ H r y = z then (1:ℝ) else 0) = N / M^2 := by
    have h := hu.2 n x y z z hx hy hne hz hz
    unfold cube Levin2003.cube at h
    rw [filter_image,card_image_of_injective _ List.ofFn_injective] at h
    apply (eq_div_iff (by positivity : M^2 ≠ 0)).mpr
    rw [hM,hN,← pow_mul,Nat.mul_comm (hp.outLen n),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  have heq : ((R.filter (fun r => H r x = H r y)).card : ℝ) =
      ∑ z ∈ Z, ∑ r ∈ R, if H r x = z ∧ H r y = z then (1:ℝ) else 0 := by
    rw [sum_comm,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro r _
    have hz : H r x ∈ Z := eh_len hp hu n x hx r
    simp only [ite_and]
    simp [hz,eq_comm]
  change M * ((R.filter (fun r => H r x = H r y)).card : ℝ) ≤ N
  rw [heq, sum_congr rfl hpairs, sum_const,nsmul_eq_mul]
  change M * (M * (N / M^2)) ≤ N
  field_simp
  <;> norm_num

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

private theorem eh_push {X Y : Type} [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (g : X → Y) (h : ∀ x ∈ A, g x ∈ B) (p : Y → ℝ) :
    (𝔼 x ∈ A, p (g x)) = ∑ y ∈ B, lawOn A g y * p y := by
  have he (y : Y) : (((A.filter fun x => g x = y).card : ℝ) * p y) =
      ∑ x ∈ A, if g x = y then p y else 0 := by
    rw [← sum_filter]
    simp
  simp only [expect_eq_sum_div_card, lawOn, div_mul_eq_mul_div, he, ← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x hx => by simp [h x hx]

private theorem eh_game {X K : Type} [Fintype X] [Nonempty X] [Fintype K] [Nonempty K]
    (m n : ℕ) (H : K → X → Bits) (hmap : ∀ k x, H k x ∈ cube m)
    (hcoll : ∀ x y, x ≠ y → ((cube m).card : ℝ) *
      ((univ.filter (fun r => H r x = H r y)).card : ℝ) ≤ (univ : Finset K).card)
    (hsize : 2^(m+2*n) ≤ Fintype.card X) (pay : Bits → K → ℝ)
    (hpay : ∀ z r, 0 ≤ pay z r ∧ pay z r ≤ 1) :
    |(𝔼 x, 𝔼 r, pay (H r x) r) - (𝔼 z ∈ cube m, 𝔼 r, pay z r)| ≤ 1 / (2:ℝ)^n := by
  classical
  let S := (univ : Finset X)
  let R := (univ : Finset K)
  let Z := cube m
  let f := fun _ : X => ()
  let B := (S.image f) ×ˢ (R ×ˢ Z)
  let g := fun q : X × K => (f q.1,q.2,H q.2 q.1)
  let g' := fun q : (X × K) × Bits => (f q.1.1,q.1.2,q.2)
  let P := fun y : Unit × K × Bits => pay y.2.2 y.2.1
  have hZ : Z.Nonempty := card_pos.mp (by rw [eh_card]; positivity)
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr univ_nonempty)
  have hc := flat_conditional_leftover_hash S R Z f H univ_nonempty univ_nonempty hZ
    (fun r _ x _ => hmap r x) (fun x _ y _ => hcoll x y) _ hs
  have hzero : uniformProb S
      (fun x => ((S.filter (fun u => f u = f x)).card : ℝ) < S.card) = 0 := by
    simp [f,uniformProb]
  have hsmall : Real.sqrt ((Z.card : ℝ) / S.card) ≤ 1/(2:ℝ)^n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,one_pow,div_le_div_iff₀ hs (by positivity),one_mul,eh_card]
    norm_cast
    rw [← pow_mul, ← pow_add,Nat.mul_comm n 2]
    exact hsize
  have h1 : (𝔼 x, 𝔼 r, pay (H r x) r) = ∑ y ∈ B, lawOn (S ×ˢ R) g y * P y := by
    rw [← eh_push _ _ _ (fun q hq => mem_product.mpr ⟨mem_image_of_mem f
      (mem_product.mp hq).1, mem_product.mpr ⟨(mem_product.mp hq).2,hmap _ _⟩⟩),expect_product]
  have h2 : (𝔼 z ∈ cube m, 𝔼 r, pay z r) =
      ∑ y ∈ B, lawOn ((S ×ˢ R) ×ˢ Z) g' y * P y := by
    rw [← eh_push _ _ _ (fun q hq => mem_product.mpr ⟨mem_image_of_mem f
      (mem_product.mp (mem_product.mp hq).1).1, mem_product.mpr
      ⟨(mem_product.mp (mem_product.mp hq).1).2, (mem_product.mp hq).2⟩⟩),
      expect_product,expect_product]
    simp only [S,R,Z,g',P,Fintype.expect_const]
    rw [expect_comm]
  rw [h1,h2,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let D := lawOn (S ×ˢ R) g
  let E := lawOn ((S ×ˢ R) ×ˢ Z) g'
  have hd : statDistOn B D E ≤ 1 / 2 * (1 / (2:ℝ)^n) := by
    rw [hzero,zero_add] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  refine le_trans (b := ∑ y ∈ B, |D y - E y|) (sum_le_sum ?_) ?_
  · intro y _
    rw [← sub_mul,abs_mul,abs_of_nonneg (hpay _ _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hpay _ _).2
  · unfold statDistOn at hd
    linarith

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

theorem endHash (hp : HashFamily) (hu : hp.IsUniversal) (n k m : ℕ)
    (hi : hp.inLen n = k) (ho : hp.outLen n = m) (mask fixed : Fin k → Bool)
    (enough : m + 2*n ≤ (Finset.univ.filter fun i => mask i = true).card)
    (pay : Bits → (Fin (hp.keyLen n) → Bool) → ℝ) (hpay : ∀ z r, 0 ≤ pay z r ∧ pay z r ≤ 1) :
    |(𝔼 b : Fin k → Bool, 𝔼 r : Fin (hp.keyLen n) → Bool,
      pay (hp.eval n (List.ofFn r) (List.ofFn (fun i => if mask i then b i else fixed i))) r) -
      (𝔼 z : Fin m → Bool, 𝔼 r : Fin (hp.keyLen n) → Bool, pay (List.ofFn z) r)| ≤ 1 / (2:ℝ)^n := by
  classical
  let p := fun i => mask i = true
  let X := {i // p i} → Bool
  let K := Fin (hp.keyLen n) → Bool
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  let emb := fun x : X => List.ofFn (fun i => if h : p i then x ⟨i,h⟩ else fixed i)
  let H := fun (r : K) (x : X) => hp.eval n (List.ofFn r) (emb x)
  have hmem (x : X) : emb x ∈ cube (hp.inLen n) := by
    rw [hi]
    exact eh_mem .. 
  have hinj : Function.Injective emb := by
    intro x y h
    have he := List.ofFn_injective h
    funext i
    simpa only [dif_pos i.property] using congrFun he i.val
  have hmap (r : K) (x : X) : H r x ∈ cube m := by
    rw [← ho]
    exact eh_len hp hu n _ (hmem x) r
  have hc (x y : X) (hne : x ≠ y) : ((cube m).card : ℝ) *
      ((univ.filter (fun r => H r x = H r y)).card : ℝ) ≤ (univ : Finset K).card := by
    rw [← ho]
    exact eh_coll hp hu n _ _ (hmem x) (hmem y) (hinj.ne hne)
  have hs : 2^(m+2*n) ≤ Fintype.card X := by
    rw [Fintype.card_fun, Fintype.card_subtype, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) enough
  have hactual :
      (𝔼 b : Fin k → Bool, 𝔼 r : K,
        pay (hp.eval n (List.ofFn r) (List.ofFn (fun i => if mask i then b i else fixed i))) r) =
      𝔼 x : X, 𝔼 r : K, pay (H r x) r := by
    refine (Fintype.expect_equiv e _ (fun v => 𝔼 r : K, pay (H r v.1) r) ?_).trans ?_
    · intro b
      apply expect_congr rfl
      intro r _
      unfold H emb
      congr 3
    · rw [← univ_product_univ,expect_product]
      simp only [Fintype.expect_const]
      rfl
  have hideal : (𝔼 z ∈ cube m, 𝔼 r : K, pay z r) =
      𝔼 z : Fin m → Bool, 𝔼 r : K, pay (List.ofFn z) r := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
    unfold cube Levin2003.cube
    rw [sum_image List.ofFn_injective.injOn,card_image_of_injective _ List.ofFn_injective]
  rw [hactual,← hideal]
  exact eh_game m n H hmap hc hs pay hpay

end HILL.PRG.Stage

-- Uniform Hoeffding bound adapted from kmehltretter82, Prove2Me 60ed1103-ce11-4840-9993-39c0c8f7a32d (Apache-2.0).
section HILL416_Hoeffding

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace HILL.PRG.Stage.MarkBound

private theorem uniformPi {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (k : ℕ) :
    (Measure.pi fun _ : Fin k => (PMF.uniformOfFintype A).toMeasure) =
      (PMF.uniformOfFintype (Fin k → A)).toMeasure := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformOfFintype_apply]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

private theorem integral_uniformFintype {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (W : A → ℝ) :
    ∫ x, W x ∂(PMF.uniformOfFintype A).toMeasure =
      (∑ x, W x) / (Fintype.card A : ℝ) := by
  rw [PMF.integral_eq_sum]
  simp [ENNReal.toReal_inv, div_eq_mul_inv, mul_comm, Finset.sum_mul]

private theorem finiteUniformLowerTail {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (W : A → ℝ) {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η)
    (hW : ∀ x, W x ∈ Set.Icc 0 B) {k : ℕ} (hk : 0 < k) :
    let μ := (PMF.uniformOfFintype (Fin k → A)).toMeasure
    μ.real {x | (∑ i : Fin k, W (x i)) <
      (k : ℝ) * ((∑ z, W z) / (Fintype.card A : ℝ) - η)} ≤
      Real.exp (-(2 * (k : ℝ) * η ^ 2) / B ^ 2) := by
  dsimp only
  rw [← uniformPi]
  let μ := (PMF.uniformOfFintype A).toMeasure
  let ν := Measure.pi fun _ : Fin k => μ
  let m := (∑ x, W x) / (Fintype.card A : ℝ)
  let V : Fin k → (Fin k → A) → ℝ := fun i x => m - W (x i)
  have hWV : Measurable fun x : A => m - W x := Measurable.of_discrete
  have hInd : iIndepFun V ν :=
    iIndepFun_pi (X := fun _ : Fin k => fun x : A => m - W x) (fun _ => hWV.aemeasurable)
  have hM (i : Fin k) :
      (∫ x : Fin k → A, W (x i) ∂ν) = m := by
    have hp : MeasurePreserving (Function.eval i) ν μ :=
      measurePreserving_eval (fun _ : Fin k => μ) i
    calc
      _ = ∫ z, W z ∂(Measure.map (Function.eval i) ν) :=
        (integral_map hp.measurable.aemeasurable
          (show Measurable W from Measurable.of_discrete).aestronglyMeasurable).symm
      _ = m := by rw [hp.map_eq]; exact integral_uniformFintype W
  let c : ℝ≥0 := (‖B - (0 : ℝ)‖₊ / 2) ^ 2
  have hSub (i : Fin k) (_ : i ∈ (Finset.univ : Finset (Fin k))) :
      HasSubgaussianMGF (V i) c ν := by
    have hMeas : Measurable fun x : Fin k → A => W (x i) :=
      (show Measurable W from Measurable.of_discrete).comp (measurable_pi_apply i)
    have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) hMeas.aemeasurable
      (ae_of_all ν fun x => hW (x i))
    rw [hM i] at h
    simpa [V, c, Pi.neg_def, neg_sub] using h.neg
  have hHoeffding :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hInd hSub
      (mul_nonneg (Nat.cast_nonneg k) hη)
  have hEvent :
      {x : Fin k → A | (∑ i : Fin k, W (x i)) < (k : ℝ) * (m - η)} ⊆
      {x : Fin k → A | (k : ℝ) * η ≤ ∑ i : Fin k, V i x} := by
    intro x hx
    change (k : ℝ) * η ≤ ∑ i : Fin k, (m - W (x i))
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change (∑ i : Fin k, W (x i)) < (k : ℝ) * (m - η) at hx
    linarith
  refine (measureReal_mono hEvent).trans (hHoeffding.trans_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, c, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_two, sub_zero, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hB, mul_pow]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hB.ne', hk']
end HILL.PRG.Stage.MarkBound
end HILL416_Hoeffding
namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory

private lemma mark_tail {A : Type} [Fintype A] [Nonempty A]
    (W : A → Bool) {k d : ℕ} (hk : 0 < k) (η : ℝ) (hη : 0 ≤ η)
    (hd : (d : ℝ) ≤ k * ((𝔼 a, if W a then (1:ℝ) else 0) - η)) :
    (𝔼 x : Fin k → A, if (univ.filter fun i => W (x i) = true).card < d then (1:ℝ) else 0)
      ≤ Real.exp (-(2 * (k:ℝ) * η^2)) := by
  classical
  let : MeasurableSpace A := ⊤
  let : DiscreteMeasurableSpace A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let F : A → ℝ := fun a => if W a then 1 else 0
  let E : Set (Fin k → A) := {x | (univ.filter fun i => W (x i) = true).card < d}
  let μ := (PMF.uniformOfFintype (Fin k → A)).toMeasure
  have hE : (𝔼 x : Fin k → A, if (univ.filter fun i => W (x i) = true).card < d then (1:ℝ) else 0) = μ.real E := by
    simp only [μ, measureReal_def, PMF.uniformOfFintype]
    rw [PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Finset.card_univ, Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 3; ext; simp [E]
  have hb := MarkBound.finiteUniformLowerTail F (show (0:ℝ) < 1 by norm_num) hη
    (by intro x; simp only [F,Set.mem_Icc]; split <;> simp) hk
  simp only [one_pow, div_one] at hb
  rw [hE]
  refine (measureReal_mono ?_).trans hb
  intro x hx
  rw [Fintype.expect_eq_sum_div_card] at hd
  change (∑ i, F (x i)) < _
  refine lt_of_lt_of_le ?_ hd
  simp only [F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_lt]
  exact hx

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 500

theorem marks {X V : Type} [Fintype X] [Fintype V] [Nonempty X] [Nonempty V]
    {n k t r u m : ℕ} [NeZero t] (hn : 1 ≤ n) (hk : 125*n^3 ≤ k) (ht : k ≤ t)
    (hu : u ≤ t) (hp : ℝ) (hq : |hp - (u:ℝ)/t| ≤ 1 / (t:ℝ))
    (hm : m = Nat.floor ((k:ℝ)*hp - 2*(k:ℝ)^((2:ℝ)/3))) (hpos : 1 / (n:ℝ) ≤ hp) :
    (𝔼 z : Fin k → Tape X V k t r,
      if (Finset.univ.filter fun i => mark u (z i).1 = true).card < m + 2*n then (1:ℝ) else 0)
       ≤ Real.exp (-(n:ℝ)) := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hk' : (0:ℝ) < k := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let y := (k:ℝ)^((1:ℝ)/3)
  have hy : 0 < y := by unfold y; positivity
  have hy2 : y^2 = (k:ℝ)^((2:ℝ)/3) := by
    unfold y; rw [← Real.rpow_mul_natCast hk'.le]; norm_num
  have hy3 : y^3 = (k:ℝ) := by
    unfold y; rw [← Real.rpow_mul_natCast hk'.le]; norm_num
  have h5 : 5*(n:ℝ) ≤ y := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hy.le (show (3:ℕ) ≠ 0 by decide), hy3, mul_pow]
    norm_num
    exact_mod_cast hk
  have hfloor : (m:ℝ) ≤ (k:ℝ)*hp - 2*y^2 := by
    rw [← hy2] at hm
    rw [hm]
    apply Nat.floor_le
    rw [sub_nonneg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpos hk'.le)
    rw [mul_one_div, le_div_iff₀ (by positivity), ← hy3]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*(n:ℝ) ≤ y by linarith) (sq_nonneg y)]
  have ht0 : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have hdiff : (k:ℝ) * (hp - (u:ℝ)/t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (abs_le.mp hq).2 hk'.le).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ht
  have hmean : (𝔼 z : Tape X V k t r, if mark u z.1 then (1:ℝ) else 0) = (u:ℝ)/t := by
    unfold Tape
    rw [← univ_product_univ, expect_product]
    dsimp only
    trans (𝔼 i : Fin t, if mark u i then (1:ℝ) else 0)
    · apply expect_congr rfl; intro i _
      exact Fintype.expect_const (ι := (Fin t → X) × (Fin t → Fin r → Env X V k)) (if mark u i then (1:ℝ) else 0)
    simpa using mark_mean t u hu (fun b => if b then (1:ℝ) else 0)
  refine (mark_tail (fun z : Tape X V k t r => mark u z.1) (d:=m+2*n) hk0
    (1/y) (by positivity) ?_).trans ?_
  · rw [hmean]
    push_cast
    have hη : (k:ℝ) * (1/y) = y^2 := by rw [← hy3]; field_simp
    nlinarith [sq_nonneg (y - 1)]

  · apply Real.exp_le_exp.mpr
    have hη : 2 * (k:ℝ) * (1/y)^2 = 2*y := by
      rw [← hy3]; field_simp
    linarith

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Realizes Finset
open scoped Classical
set_option maxHeartbeats 1000000

def fw (m s : ℕ) : ℕ := s * Nat.clog 2 m

theorem fw_pt {α : Type} {i : α → Bits} {m s : α → ℕ}
    (hm : N i m) (hs : N i s) : N i (fun a => fw (m a) (s a)) :=
  hs.mul hm.clog

namespace Rejection

noncomputable def binary (k : ℕ) : Fin (2^k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective (fun j b => j.val.testBit b.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => compact_inj rfl (congrArg List.ofFn h), by simp⟩)

noncomputable def blocks (s k : ℕ) :
    (Fin (s*k) → Bool) ≃ (Fin s → Fin (2^k)) :=
  ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight (fun _ => (binary k).symm))

theorem blocks_bit (s k : ℕ) (w : Fin (s*k) → Bool) (j : Fin s) (b : Fin k) :
    (blocks s k w j).val.testBit b.val = w (finProdFinEquiv (j,b)) :=
  congrFun ((binary k).apply_symm_apply (fun l => w (finProdFinEquiv (j,l)))) b

def firstTry (m r : ℕ) : (s : ℕ) → (Fin s → Fin r) → ℕ
  | 0, _ => m
  | s+1, w => if (w 0).val < m then (w 0).val else firstTry m r s (fun j => w j.succ)

theorem success {m r s : ℕ} {w : Fin s → Fin r} {x : ℕ} (hx : x < m) :
    firstTry m r s w = x ↔ ∃ j, (w j).val = x ∧ ∀ l, l < j → m ≤ (w l).val := by
  induction s with
  | zero => simp [firstTry,ne_of_gt hx]
  | succ s ih =>
    rw [firstTry, Fin.exists_fin_succ]
    by_cases h : (w 0).val < m
    · rw [if_pos h]
      constructor
      · exact fun he => .inl ⟨he,by simp⟩
      · rintro (⟨he,_⟩|⟨j,_,hj⟩)
        · exact he
        · exact absurd (hj 0 (Fin.succ_pos j)) (not_le_of_gt h)
    · rw [if_neg h,ih]
      simp only [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, true_implies,
        le_of_not_gt h,true_and]
      have hn : (w 0).val ≠ x := by omega
      simp [hn]
end Rejection
end HILL.PRG.Stage
namespace HILL.PRG.Stage.Rejection
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1000000

theorem step_avg {m r : ℕ} [NeZero m] (hr : m ≤ r) (g : ℕ → ℝ) (z : ℝ) :
    (𝔼 u : Fin r, if u.val < m then g u.val else z) =
      (m:ℝ)/r * (𝔼 x : Fin m, g x.val) + (1-(m:ℝ)/r) * z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.isLt,if_true,
    Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  field_simp
  ring

theorem first_avg {m r : ℕ} [NeZero m] (hr : m ≤ r) (s : ℕ) (g : ℕ → ℝ) (hg : g m = 0) :
    (𝔼 w : Fin s → Fin r, g (firstTry m r s w)) =
      (1 - (1-(m:ℝ)/r)^s) * (𝔼 x : Fin m, g x.val) := by
  let : NeZero r := ⟨(lt_of_lt_of_le (NeZero.pos m) hr).ne'⟩
  induction s with
  | zero => simp [firstTry, hg]
  | succ s ih =>
    let e := Fin.consEquiv (n := s) (fun _ => Fin r)
    have he := Fintype.expect_equiv e
      (fun p => if p.1.val < m then g p.1.val else g (firstTry m r s p.2))
      (fun w => g (firstTry m r (s+1) w)) (by
        rintro ⟨x,w⟩
        change (if x.val < m then g x.val else g (firstTry m r s w)) =
          g (firstTry m r (s+1) (Fin.cons x w))
        rw [firstTry,Fin.cons_zero]
        simp only [Fin.cons_succ]
        split <;> rfl)
    rw [← he,← univ_product_univ, expect_product]
    have hx (u : Fin r) : (𝔼 w : Fin s → Fin r,
        if u.val < m then g u.val else g (firstTry m r s w)) =
        if u.val < m then g u.val else (1 - (1-(m:ℝ)/r)^s) * (𝔼 x : Fin m, g x.val) := by
      by_cases h : u.val < m
      · simp [h]
      · simp only [h,if_false,ih]
    simp only [hx]
    rw [step_avg hr,pow_succ]
    ring
end HILL.PRG.Stage.Rejection
namespace HILL.PRG.Stage
open Realizes Finset Rejection
open scoped Classical BigOperators
set_option maxHeartbeats 1000000

noncomputable def rawFin (m s : ℕ) (w : Fin (fw m s) → Bool) : ℕ :=
  firstTry m _ s (blocks s (Nat.clog 2 m) w)

noncomputable def drawFin (m s : ℕ) [NeZero m] (w : Fin (fw m s) → Bool) : Fin m :=
  if h : rawFin m s w < m then ⟨_,h⟩ else 0

noncomputable def okFin (m s : ℕ) [NeZero m] (w : Fin (fw m s) → Bool) : Bool :=
  decide (rawFin m s w < m)

theorem Rejection.range_bound (m : ℕ) [NeZero m] : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  have h : m - 1 + 1 = m := Nat.sub_add_cancel (NeZero.pos m)
  simpa only [scale,width,h] using scale_le (m-1)

theorem drawFin_uniform (m s : ℕ) [NeZero m] : ∃ p : ℝ, 1 - 1/(2:ℝ)^s ≤ p ∧ p ≤ 1 ∧
    ∀ f : Fin m → ℝ, (𝔼 w, if okFin m s w then f (drawFin m s w) else 0) = p * (𝔼 x, f x) := by
  let r := 2 ^ Nat.clog 2 m
  have hr : m ≤ r := Nat.le_pow_clog (by decide) _
  have hr0 : (0:ℝ) < r := by exact_mod_cast lt_of_lt_of_le (NeZero.pos m) hr
  have ht : 1 - (m:ℝ)/r ≤ 1/2 := by
    have hh : (r:ℝ) ≤ 2 * m := by exact_mod_cast range_bound m
    rw [sub_le_comm, le_div_iff₀ hr0]
    linarith
  have hn : 0 ≤ 1 - (m:ℝ)/r :=
    sub_nonneg.mpr ((div_le_one hr0).mpr (by exact_mod_cast hr))
  refine ⟨1 - (1-(m:ℝ)/r)^s,sub_le_sub_left ?_ _, sub_le_self _ (pow_nonneg hn _), ?_⟩
  · simpa [div_pow] using pow_le_pow_left₀ hn ht s
  intro f
  let g (t : ℕ) : ℝ := if h : t < m then f ⟨t,h⟩ else 0
  have h := first_avg hr s g (by simp [g])
  have hg (x : Fin m) : g x.val = f x := by simp [g]
  simp only [hg] at h
  refine Eq.trans (Fintype.expect_equiv (blocks s (Nat.clog 2 m)) _ _ ?_) h
  intro w
  change _ = g (rawFin m s w)
  by_cases hw : rawFin m s w < m <;> simp [drawFin,okFin,g,hw]
end HILL.PRG.Stage
namespace HILL.PRG.Stage.Rejection
open Realizes Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {α : Type} {i : α → Bits} {m s : α → ℕ} [∀ a, NeZero (m a)]
  {w : (a : α) → Fin (fw (m a) (s a)) → Bool}

theorem blocks_pt {j : (a : α) → Fin (s a)}
    (hm : N i m) (hw : R i (fun a => List.ofFn (w a))) (hj : N i (fun a => (j a).val)) :
    N i (fun a => (blocks (s a) (Nat.clog 2 (m a)) (w a) (j a)).val) := by
  let k (a : α) := Nat.clog 2 (m a)
  let v (a : α) := blocks (s a) (k a) (w a) (j a)
  have hr : N i (fun a => 2^k a) :=
    hm.clog.powBound ((N.const i 2).mul hm) (fun a => range_bound _)
  have hc : R i (fun a => compact (k a) (v a)) := by
    refine R.ofFn (f := fun a b => (v a).val.testBit b.val) hm.clog ?_
    have hn := (N.index i k).add ((hm.clog.mul hj).lift k)
    have hb (p : Row k) : p.2.val + k p.1 * (j p.1).val < (List.ofFn (w p.1)).length := by
      rw [List.length_ofFn]
      exact (finProdFinEquiv (j p.1,p.2)).isLt
    refine ((hw.lift k).bit hn hb).congr ?_
    intro p
    rw [List.getElem_ofFn]
    exact congrArg (fun b => [b]) (blocks_bit _ _ (w p.1) (j p.1) p.2).symm
  exact (R.decode (j := v) hr hm.clog (fun _ => rfl) hc).index_val

theorem match_pt {x : (a : α) → Fin (m a)}
    (hm : N i m) (hs : N i s) (hw : R i (fun a => List.ofFn (w a)))
    (hx : N i (fun a => (x a).val)) :
    Test i (fun a => rawFin (m a) (s a) (w a) = (x a).val) := by
  let u (a : α) := blocks (s a) (Nat.clog 2 (m a)) (w a)
  let t (p : Row s) := s p.1
  have h1 : N (rowIn i s) (fun p => (u p.1 p.2).val) :=
    blocks_pt (j := fun p : Row s => p.2) (hm.lift s) (hw.lift s) (N.index i s)
  have h2 : N (rowIn (rowIn i s) t) (fun p => (u p.1.1 p.2).val) :=
    blocks_pt (j := fun p : Row t => p.2) ((hm.lift s).lift t) ((hw.lift s).lift t)
      (N.index _ t)
  have ht : Test (rowIn i s) (fun p => ∀ l, l < p.2 → m p.1 ≤ (u p.1 l).val) := by
    have hl := (((N.index i s).lift t).le (N.index _ t)).not
    have hh := (((hm.lift s).lift t).le h2).not
    refine Test.all (P := fun p l => l < p.2 → m p.1 ≤ (u p.1 l).val)
      (hs.lift s) ((hl.and hh).not.congr ?_)
    intro p
    simp
  have hf := Test.ex (p := fun a j => (u a j).val = (x a).val ∧
    ∀ l, l < j → m a ≤ (u a l).val) hs ((h1.eq (hx.lift s)).and ht)
  exact hf.congr (fun a => (success (x a).isLt).symm)
end HILL.PRG.Stage.Rejection
namespace HILL.PRG.Stage
open Realizes Finset Rejection
open scoped Classical BigOperators
set_option maxHeartbeats 1000000

theorem drawFin_pt {α : Type} {i : α → Bits} {m s : α → ℕ} [∀ a, NeZero (m a)]
    {w : (a : α) → Fin (fw (m a) (s a)) → Bool}
    (hm : N i m) (hs : N i s) (hw : R i (fun a => List.ofFn (w a))) :
    N i (fun a => (drawFin (m a) (s a) (w a)).val) ∧ R i (fun a => [okFin (m a) (s a) (w a)]) := by
  let z (a : α) := rawFin (m a) (s a) (w a)
  have hx : Test (rowIn i m) (fun p => z p.1 = p.2.val) :=
    match_pt (x := fun p : Row m => p.2) (hm.lift m) (hs.lift m) (hw.lift m)
      (N.index i m)
  have hok : Test i (fun a => z a < m a) := by
    refine (Test.ex (p := fun a j => z a = j.val) hm hx).congr ?_
    intro a
    constructor
    · rintro ⟨j,h⟩
      exact h.symm ▸ j.isLt
    · exact fun h => ⟨⟨_,h⟩,rfl⟩
  constructor
  · have hn := N.sum (f := fun a j => j.val * if z a = j.val then 1 else 0)
      hm (((N.index i m).mul hx.num).congr (by intro p; by_cases h : z p.1 = p.2.val <;> simp [h]))
    refine hn.congr ?_
    intro a
    by_cases h : z a < m a
    · let b : Fin (m a) := ⟨z a,h⟩
      have he (j : Fin (m a)) : z a = j.val ↔ j = b := eq_comm.trans (show j.val = b.val ↔ j = b from Fin.ext_iff.symm)
      simp [he,b,drawFin,show rawFin (m a) (s a) (w a) < m a from h,z]
    · have he (j : Fin (m a)) : z a ≠ j.val := fun e => h (e.symm ▸ j.isLt)
      simp [he,drawFin,show ¬rawFin (m a) (s a) (w a) < m a from h]
  · refine (R.ite hok (R.const i [true]) (R.const i [false])).congr ?_
    intro a
    by_cases h : rawFin (m a) (s a) (w a) < m a <;> simp [okFin,z,h]
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 2000000

variable {α β : Type} {i : α → Bits} {d : β → Bits}

theorem onNat {k : α → ℕ} (hk : N i k) (q : β → α)
    (hi : R d (fun b => i (q b))) : N d (fun b => k (q b)) :=
  hk.word.bind q hi

theorem selectBest {t : α → ℕ} [∀ a, NeZero (t a)] (ht : N i t)
    (s : (a : α) → Fin (t a) → ℕ)
    (hs : N (rowIn i t) (fun p => s p.1 p.2)) :
    N i (fun a => (best (s a)).val) := by
  let T := fun p : Row t => t p.1
  let M := fun a (j : Fin (t a)) => ∀ v, s a v ≤ s a j
  have hm : Test (rowIn i t) (fun p => M p.1 p.2) := by
    refine Test.all (P := fun p j => s p.1 j ≤ s p.1 p.2) (ht.lift t)
      (N.le ?_ (hs.lift T))
    exact onNat hs (fun p : Row T => ⟨p.1.1,p.2⟩) ((N.index _ T).enc (((R.input i).lift t).lift T))
  have he : Test (rowIn (rowIn i t) T) (fun p => M p.1.1 p.2) :=
    onNat hm.num (fun p : Row T => ⟨p.1.1,p.2⟩) ((N.index _ T).enc (((R.input i).lift t).lift T))
  have hle := ((N.index i t).lift T).le (N.index (rowIn i t) T)
  have hp := Test.all (P := fun p j => M p.1 j → p.2.val ≤ j.val) (ht.lift t)
    ((he.and hle.not).not.congr (fun _ => by tauto))
  refine N.select (P := fun a j => M a j ∧ ∀ v, M a v → j.val ≤ v.val)
    ht (hm.and hp) (fun a => (best (s a)).isLt) ?_
  intro a j
  exact (best_iff (s a) j).symm.trans Fin.ext_iff

theorem getCell {X : β → Type} {k : β → ℕ} (W : (b : β) → Wire (X b))
    (f : (b : β) → Fin (k b) → X b) (j : (b : β) → Fin (k b))
    (hf : R d (fun b => ((W b).vec (k b)).code (f b)))
    (hw : N d (fun b => (W b).len)) (hj : N d (fun b => (j b).val)) :
    R d (fun b => (W b).code (f b (j b))) :=
  (R.chunk (g := fun b a => (W b).code (f b a)) hf hw
    (fun b _ => (W b).size _)).bind (fun b => ⟨b,j b⟩) (hj.enc (R.input _))

theorem updJoin {k : β → ℕ} (f : (b : β) → Fin (k b) → Bits)
    (j : (b : β) → Fin (k b)) (x : β → Bits)
    (hk : N d k) (hf : R (rowIn d k) (fun p => f p.1 p.2))
    (hj : N d (fun b => (j b).val)) (hx : R d x) :
    R d (fun b => join (Function.update (f b) (j b) (x b))) := by
  refine R.flat (f := fun b => Function.update (f b) (j b) (x b)) hk
    ((R.ite ((N.index d k).eq (hj.lift k)) (hx.lift k) hf).congr ?_)
  intro p
  by_cases e : p.2 = j p.1
  · simp [e]
  · simp [← Fin.ext_iff, e]

def histWire {X : Type} (A : Wire X) (k : ℕ) : Wire (Hist X k) := (bw.prod A).vec k

theorem updHist {k : β → ℕ} {X : β → Type} (A : (b : β) → Wire (X b))
    (h : (b : β) → Hist (X b) (k b)) (j : (b : β) → Fin (k b))
    (c : β → Bool) (x : (b : β) → X b)
    (hk : N d k) (ha : N d (fun b => (A b).len))
    (hh : R d (fun b => (histWire (A b) (k b)).code (h b)))
    (hj : N d (fun b => (j b).val)) (hc : R d (fun b => [c b]))
    (hx : R d (fun b => (A b).code (x b))) :
    R d (fun b => (histWire (A b) (k b)).code (Function.update (h b) (j b) (c b,x b))) := by
  let f := fun b a => (bw.prod (A b)).code (h b a)
  have hf := R.chunk (g := f) hh ((N.const _ 1).add ha)
    (fun b _ => (bw.prod (A b)).size _)
  refine (updJoin f j _ hk hf hj (hc.append hx)).congr ?_
  intro b
  apply congrArg join
  funext a
  by_cases e : a = j b
  · subst a
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne e]
    rfl

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 2000000

variable {α β : Type} {i : α → Bits} {d : β → Bits}
    {X V : α → Type} {k t r u l : α → ℕ}
    {A : (a : α) → Wire (X a)} {B : (a : α) → Wire (V a)}
    {G : (a : α) → Game (X a) (V a) (k a)}
    (hA : N i (fun a => (A a).len)) (hB : N i (fun a => (B a).len))
    (hk : N i k) (ht : N i t) (hr : N i r) (hu : N i u)
    (hb : R (fun p : Σ a, X a => feed (i p.1) ((A p.1).code p.2))
      (fun p => [(G p.1).bit p.2]))
    (hrow : R (fun p : Σ a, X a × Bool => feed (i p.1) ((A p.1).code p.2.1 ++ [p.2.2]))
      (fun p => (G p.1).row p.2.1 p.2.2))
    (hsize : ∀ a x b, ((G a).row x b).length = l a)
    (htest : R (fun p : Σ a, {f : Fin (k a) → Bits // ∀ j, (f j).length = l a} × V a =>
      feed (i p.1) (join p.2.1.val ++ (B p.1).code p.2.2))
      (fun p => [(G p.1).test p.2.1.val p.2.2])) 

include hA hk hb hrow in
theorem execRows (q : β → α) (hi : R d (fun b => i (q b))) (j : β → ℕ)
    (h : (b : β) → Hist (X (q b)) (k (q b))) (w : (b : β) → Env (X (q b)) (V (q b)) (k (q b)))
    (hj : N d j) (hh : R d (fun b => (histWire (A (q b)) (k (q b))).code (h b)))
    (hw : R d (fun b => (envWire (A (q b)) (B (q b)) (k (q b))).code (w b))) :
    R (rowIn d (fun b => k (q b))) (fun p => rows (G (q p.1)) (j p.1) (h p.1) (w p.1) p.2) := by
  let K b := k (q b)
  let D := rowIn d K
  have hK := onNat hk q hi
  have hL := onNat hA q hi
  let W b := (A (q b)).vec (K b)
  let U b := bw.vec (K b)
  have henv := R.split (i := d) (x := fun b => (W b).code (w b).1)
    (y := fun b => (U b).code (w b).2.1 ++ (B (q b)).code (w b).2.2)
    hw (hK.mul hL) (fun b => (W b).size _)
  have he := R.split henv.2 (hK.mul (N.const _ 1)) (fun b => (U b).size _)
  have heX := R.chunk (g := fun b a => (A (q b)).code ((w b).1 a)) henv.1 hL
    (fun b _ => (A (q b)).size _)
  have heC := R.chunk (g := fun b a => [(w b).2.1 a]) he.1 (N.const _ 1) (fun _ _ => rfl)
  have hhist := R.chunk (g := fun b a => [(h b a).1] ++ (A (q b)).code (h b a).2) hh
    ((N.const _ 1).add hL) (fun b _ => (bw.prod (A (q b))).size _)
  have hc := hhist.split (N.const _ 1) (fun _ => rfl)
  let Q (p : Row K) := q p.1
  have bit (x : (p : Row K) → X (Q p)) (hx : R D (fun p => (A (Q p)).code (x p))) :
      R D (fun p => [(G (Q p)).bit (x p)]) :=
    hb.bind (fun p : Row K => ⟨Q p,x p⟩) ((hi.lift K).len.enc ((hi.lift K).append hx))
  have row (x : (p : Row K) → X (Q p)) (c : Row K → Bool)
      (hx : R D (fun p => (A (Q p)).code (x p))) (hC : R D (fun p => [c p])) :
      R D (fun p => (G (Q p)).row (x p) (c p)) :=
    hrow.bind (fun p : Row K => ⟨Q p,x p,c p⟩)
      ((hi.lift K).len.enc ((hi.lift K).append (hx.append hC)))
  let x := fun p : Row K => (h p.1 p.2).2
  let v := fun p : Row K => (w p.1).1 p.2
  let c := fun p : Row K =>
    if (h p.1 p.2).1 then (w p.1).2.1 p.2 else (G (Q p)).bit (x p)
  have hc' : R D (fun p => [c p]) := by
    refine (R.ite (Test.singleton hc.1) heC (bit x hc.2)).congr ?_
    intro p
    simp only [c]
    split <;> rfl
  refine (R.ite ((hj.lift K).le (N.index d K)).not
    (row x c hc.2 hc') (row v _ heX (bit v heX))).congr ?_
  intro p
  simp only [not_le,rows,x,v,c,Q]

include hk hA htest in
theorem execTest (q : β → α) (hi : R d (fun b => i (q b)))
    (w : (b : β) → Env (X (q b)) (V (q b)) (k (q b)))
    (hw : R d (fun b => (envWire (A (q b)) (B (q b)) (k (q b))).code (w b)))
    (f : (b : β) → Fin (k (q b)) → Bits) (hf : ∀ b j, (f b j).length = l (q b))
    (hF : R d (fun b => join (f b))) :
    R d (fun b => [(G (q b)).test (f b) (w b).2.2]) := by
  have hK := onNat hk q hi
  have hL := onNat hA q hi
  let W b := (A (q b)).vec (k (q b))
  let U b := bw.vec (k (q b))
  have henv := R.split (i := d) (x := fun b => (W b).code (w b).1)
    (y := fun b => (U b).code (w b).2.1 ++ (B (q b)).code (w b).2.2)
    hw (hK.mul hL) (fun b => (W b).size _)
  have he := R.split henv.2 (hK.mul (N.const _ 1)) (fun b => (U b).size _)
  exact htest.bind (fun b : β => ⟨q b, ⟨f b,hf b⟩,(w b).2.2⟩)
    (hi.len.enc (hi.append (hF.append he.2)))

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 2000000

variable {α β : Type} {i : α → Bits} {d : β → Bits}
    {X V : α → Type} {k t r u l : α → ℕ}
    {A : (a : α) → Wire (X a)} {B : (a : α) → Wire (V a)}
    {G : (a : α) → Game (X a) (V a) (k a)}
    (hA : N i (fun a => (A a).len)) (hB : N i (fun a => (B a).len))
    (hk : N i k) (ht : N i t) (hr : N i r) (hu : N i u)
    (hb : R (fun p : Σ a, X a => feed (i p.1) ((A p.1).code p.2))
      (fun p => [(G p.1).bit p.2]))
    (hrow : R (fun p : Σ a, X a × Bool => feed (i p.1) ((A p.1).code p.2.1 ++ [p.2.2]))
      (fun p => (G p.1).row p.2.1 p.2.2))
    (hsize : ∀ a x b, ((G a).row x b).length = l a)
    (htest : R (fun p : Σ a, {f : Fin (k a) → Bits // ∀ j, (f j).length = l a} × V a =>
      feed (i p.1) (join p.2.1.val ++ (B p.1).code p.2.2))
      (fun p => [(G p.1).test p.2.1.val p.2.2])) 
include hA hk hb hrow hsize htest in
theorem execScore (q : β → α) (hi : R d (fun b => i (q b)))
    (j : (b : β) → Fin (k (q b)))
    (h : (b : β) → Hist (X (q b)) (k (q b))) (c : β → Bool)
    (x : (b : β) → X (q b)) (w : (b : β) → Env (X (q b)) (V (q b)) (k (q b)))
    (hj : N d (fun b => (j b).val))
    (hh : R d (fun b => (histWire (A (q b)) (k (q b))).code (h b)))
    (hc : R d (fun b => [c b])) (hx : R d (fun b => (A (q b)).code (x b)))
    (hw : R d (fun b => (envWire (A (q b)) (B (q b)) (k (q b))).code (w b))) :
    R d (fun b => [score (G (q b)) (j b) (h b) (c b) (x b) (w b)]) := by
  let H := fun b => Function.update (h b) (j b) (c b,x b)
  let F := fun b => rows (G (q b)) ((j b).val+1) (H b) (w b)
  have hK := onNat hk q hi
  have hh' := updHist _ h j c x hK (onNat hA q hi) hh hj hc hx
  have hf := execRows hA hk hb hrow q hi _ H w (hj.add (N.const _ 1)) hh' hw
  refine execTest hA hk htest q hi w hw F ?_ (R.flat (f := F) hK hf)
  intro b a
  unfold F rows
  split <;> exact hsize ..

variable [∀ a, NeZero (t a)]

include hA hB hk ht hr hu hb hrow hsize htest in
theorem execStep (q : β → α) (hi : R d (fun b => i (q b)))
    (j : (b : β) → Fin (k (q b)))
    (h : (b : β) → Hist (X (q b)) (k (q b)))
    (z : (b : β) → Tape (X (q b)) (V (q b)) (k (q b)) (t (q b)) (r (q b)))
    (hj : N d (fun b => (j b).val))
    (hh : R d (fun b => (histWire (A (q b)) (k (q b))).code (h b)))
    (hz : R d (fun b => (tapeWire (A (q b)) (B (q b)) (k (q b)) (t (q b)) (r (q b))).code (z b))) :
    R d (fun b => (histWire (A (q b)) (k (q b))).code
      (step (G (q b)) (u (q b)) (j b) (h b) (z b))) := by
  let T := fun b => t (q b)
  let U := fun p : Row T => r (q p.1)
  let E := fun b => envWire (A (q b)) (B (q b)) (k (q b))
  let W := fun b => (E b).vec (r (q b))
  let Y := fun b => (A (q b)).vec (T b)
  have hK := onNat hk q hi
  have hL := onNat hA q hi
  have hT := onNat ht q hi
  have hR := onNat hr q hi
  have hE : N d (fun b => (E b).len) :=
    (hK.mul hL).add ((hK.mul (N.const _ 1)).add (onNat hB q hi))
  have hZ := R.split (x := fun b => indexBits (z b).1)
    (y := fun b => (Y b).code (z b).2.1 ++ ((W b).vec (T b)).code (z b).2.2)
    hz hT (fun _ => index_len _)
  have hY := hZ.2.split (hT.mul hL) (fun b => (Y b).size _)
  let c := fun b => mark (u (q b)) (z b).1
  have hc : R d (fun b => [c b]) := by
    have hc' := ((onNat hu q hi).le hZ.1.index_val).not
    refine (R.ite hc' (R.const d [true]) (R.const d [false])).congr ?_
    intro b
    simp only [c,mark,not_le]
    split <;> rename_i hzlt <;> simp [hzlt]
  have hx := R.chunk (g := fun b a => (A (q b)).code ((z b).2.1 a))
    hY.1 hL (fun b _ => (A (q b)).size _)
  have hw := R.chunk (g := fun b a => (W b).code ((z b).2.2 a))
    hY.2 (hR.mul hE) (fun b _ => (W b).size _)
  have he := R.chunk (g := fun (p : Row T) a => (E p.1).code ((z p.1).2.2 p.2 a))
    hw (hE.lift T) (fun p _ => (E p.1).size _)
  let Q := fun p : Row U => q p.1.1
  let s := fun b a v =>
    score (G (q b)) (j b) (h b) (c b) ((z b).2.1 a) ((z b).2.2 a v)
  have hs : R (rowIn (rowIn d T) U) (fun p => [s p.1.1 p.1.2 p.2]) :=
    execScore hA hk hb hrow hsize htest Q ((hi.lift T).lift U)
      (fun p => j p.1.1) (fun p => h p.1.1) (fun p => c p.1.1)
      (fun p => (z p.1.1).2.1 p.1.2) (fun p => (z p.1.1).2.2 p.1.2 p.2)
      ((hj.lift T).lift U) ((hh.lift T).lift U) ((hc.lift T).lift U) (hx.lift U) he
  have hcount : N (rowIn d T) (fun p => count (s p.1 p.2)) := by
    refine N.sum (f := fun p v => (s p.1 p.2 v).toNat) (hR.lift T)
      ((Test.singleton hs).num.congr ?_)
    intro p
    cases s p.1.1 p.1.2 p.2 <;> simp
  let chosen := fun b => best (fun a => count (s b a))
  have hp : N d (fun b => (chosen b).val) := selectBest hT (fun b a => count (s b a)) hcount
  have hpX := getCell (fun b => A (q b)) (fun b => (z b).2.1) chosen hY.1 hL hp
  exact updHist _ h j c (fun b => (z b).2.1 (chosen b)) hK hL hh hj hc hpX

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 2000000

variable {α β : Type} {i : α → Bits} {d : β → Bits}
    {X V : α → Type} {k t r u l : α → ℕ}
    {A : (a : α) → Wire (X a)} {B : (a : α) → Wire (V a)}
    {G : (a : α) → Game (X a) (V a) (k a)}
    (hA : N i (fun a => (A a).len)) (hB : N i (fun a => (B a).len))
    (hk : N i k) (ht : N i t) (hr : N i r) (hu : N i u)
    (hb : R (fun p : Σ a, X a => feed (i p.1) ((A p.1).code p.2))
      (fun p => [(G p.1).bit p.2]))
    (hrow : R (fun p : Σ a, X a × Bool => feed (i p.1) ((A p.1).code p.2.1 ++ [p.2.2]))
      (fun p => (G p.1).row p.2.1 p.2.2))
    (hsize : ∀ a x b, ((G a).row x b).length = l a)
    (htest : R (fun p : Σ a, {f : Fin (k a) → Bits // ∀ j, (f j).length = l a} × V a =>
      feed (i p.1) (join p.2.1.val ++ (B p.1).code p.2.2))
      (fun p => [(G p.1).test p.2.1.val p.2.2])) 
variable [∀ a, NeZero (t a)]
include hA hB hk ht hr hu hb hrow hsize htest in
theorem execPath
    (init : (a : α) → X a) (j : (a : α) → Fin (k a))
    (z : (a : α) → Fin (k a) → Tape (X a) (V a) (k a) (t a) (r a))
    (hinit : R i (fun a => (A a).code (init a)))
    (hj : N i (fun a => (j a).val))
    (hz : R i (fun a => ((tapeWire (A a) (B a) (k a) (t a) (r a)).vec (k a)).code (z a))) :
    R i (fun a => (histWire (A a) (k a)).code (path (G a) (u a) (init a) (z a) (j a).val)) := by
  let J := fun a => (j a).val
  let I := fun a => enc (i a).length (i a)
  let H := fun a n => path (G a) (u a) (init a) (z a) n
  let S := fun a n => (histWire (A a) (k a)).code (H a n)
  have h0 : R i (fun a => S a 0) := by
    exact R.flat (f := fun a _ => [false] ++ (A a).code (init a))
      hk (((R.const i [false]).append hinit).lift k)
  have hh : R I (fun a => S a (J a)) := by
    have hi : R I i := (R.input I).rest
    refine R.iterate (s := S) (k := J) (onNat hj id hi) (h0.bind id hi) ?_ ?_
    · intro a v
      exact ((histWire (A a) (k a)).size _).trans ((histWire (A a) (k a)).size _).symm
    let q := fun p : Row J => p.1
    let d := fun p : Row J => enc p.2.val (I p.1 ++ S p.1 p.2.val)
    let n := fun p : Row J => p.2.val
    let e := fun p : Row J => H p.1 (n p)
    let v := fun p : Row J => (⟨n p,p.2.isLt.trans (j p.1).isLt⟩ : Fin (k (q p)))
    have hd := R.input d
    have hn : N d n := hd.first
    have hin : R d (fun p => enc (i p.1).length (i p.1 ++ S p.1 (n p))) := by
      refine (R.rest (n := n) (x := fun p => I p.1 ++ S p.1 (n p)) hd).congr ?_
      intro p
      simp [I,enc]
    obtain ⟨hD,hE⟩ := hin.rest.split hin.first (fun _ => rfl)
    let W := fun a => tapeWire (A a) (B a) (k a) (t a) (r a)
    have hW : N i (fun a => (W a).len) :=
      ht.add ((ht.mul hA).add (ht.mul (hr.mul ((hk.mul hA).add ((hk.mul (N.const _ 1)).add hB)))))
    have hw := getCell (fun p => W (q p)) (fun p => z (q p)) v (hz.bind q hD) (onNat hW q hD) hn
    refine (execStep hA hB hk ht hr hu hb hrow hsize htest q hD v e
      (fun p => z (q p) (v p)) hn hE hw).congr ?_
    intro p
    change _ = (histWire (A p.1) (k p.1)).code
      (path (G p.1) (u p.1) (init p.1) (z p.1) (p.2.val + 1))
    rw [path, dif_pos (p.2.isLt.trans (j p.1).isLt)]
  exact hh.bind id ((R.input i).len.enc (R.input i))

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
theorem execGame {α : Type} {X V : α → Type} {k t r u l : α → ℕ} [∀ a, NeZero (t a)]
    {i : α → Bits} (A : (a : α) → Wire (X a)) (B : (a : α) → Wire (V a))
    (G : (a : α) → Game (X a) (V a) (k a))
    (init : (a : α) → X a) (y : α → Bits) (j : (a : α) → Fin (k a))
    (z : (a : α) → Fin (k a) → Tape (X a) (V a) (k a) (t a) (r a))
    (w : (a : α) → Env (X a) (V a) (k a))
    (hA : N i (fun a => (A a).len)) (hB : N i (fun a => (B a).len))
    (hk : N i k) (ht : N i t) (hr : N i r) (hu : N i u) (hl : N i l)
    (hinit : R i (fun a => (A a).code (init a))) (hy : R i y) (hyl : ∀ a, (y a).length = l a)
    (hj : N i (fun a => (j a).val))
    (hz : R i (fun a => ((tapeWire (A a) (B a) (k a) (t a) (r a)).vec (k a)).code (z a)))
    (hw : R i (fun a => (envWire (A a) (B a) (k a)).code (w a)))
    (hb : R (fun p : Σ a, X a => feed (i p.1) ((A p.1).code p.2))
      (fun p => [(G p.1).bit p.2]))
    (hrow : R (fun p : Σ a, X a × Bool => feed (i p.1) ((A p.1).code p.2.1 ++ [p.2.2]))
      (fun p => (G p.1).row p.2.1 p.2.2))
    (hsize : ∀ a x b, ((G a).row x b).length = l a)
    (htest : R (fun p : Σ a, {f : Fin (k a) → Bits // ∀ j, (f j).length = l a} × V a =>
      feed (i p.1) (join p.2.1.val ++ (B p.1).code p.2.2))
      (fun p => [(G p.1).test p.2.1.val p.2.2])) :
    R i (fun a => [probe (G a) (j a) (path (G a) (u a) (init a) (z a) (j a).val) (y a) (w a)]) := by
  let H := fun a => path (G a) (u a) (init a) (z a) (j a).val
  have hh := execPath hA hB hk ht hr hu hb hrow hsize htest init j z hinit hj hz
  let F := fun a => rows (G a) (j a).val (H a) (w a)
  have hf := execRows hA hk hb hrow id (R.input i) (fun a => (j a).val) H w hj hh hw
  have hF := updJoin F j y hk hf hj hy
  refine execTest hA hk htest id (R.input i) w hw _ ?_ hF
  intro a b
  by_cases e : b = j a
  · rw [e,Function.update_self]
    exact hyl a
  rw [Function.update_of_ne e]
  unfold rows
  split <;> exact hsize ..
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes Finset
open scoped BigOperators Classical
set_option maxHeartbeats 900000

structure Roll (X : Type) where
  U : Type
  [ft : Fintype U]
  raw : Wire U
  get : U → X
  ok : U → Bool
  cost : ℕ

attribute [instance] Roll.ft

namespace Roll
variable {X Y : Type}
def bool : Roll Bool := ⟨Bool,bw,id,fun _ => true,0⟩

def prod (a : Roll X) (b : Roll Y) : Roll (X × Y) :=
  ⟨a.U × b.U, a.raw.prod b.raw, fun p => (a.get p.1,b.get p.2),
    fun p => a.ok p.1 && b.ok p.2, a.cost+b.cost⟩

noncomputable def vec (a : Roll X) (k : ℕ) : Roll (Fin k → X) :=
  ⟨Fin k → a.U, a.raw.vec k, fun f j => a.get (f j),
    fun f => decide (∀ j, a.ok (f j) = true), k*a.cost⟩

def Good [Fintype X] (s : ℕ) (a : Roll X) : Prop :=
  Function.Injective a.raw.code ∧ Fintype.card a.U = 2 ^ a.raw.len ∧
  ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 1 - p ≤ a.cost / (2:ℝ)^s ∧ ∀ f : X → ℝ,
    (𝔼 w : a.U, if a.ok w then f (a.get w) else 0) = p * (𝔼 x, f x)

lemma goodBool (s : ℕ) : Good s bool :=
  ⟨by intro x y h; exact (List.cons.inj h).1, by decide,1,by norm_num,le_rfl,
    by simp [bool],by intro f; rw [one_mul]; rfl⟩

variable {s : ℕ} [Fintype X] [Fintype Y]

lemma Good.prod {a : Roll X} {b : Roll Y} (ha : Good s a) (hb : Good s b) :
    Good s (a.prod b) := by
  obtain ⟨ia,ca,p,hp,hp',p0,h1⟩ := ha
  obtain ⟨ib,cb,q,hq,hq',q0,h2⟩ := hb
  refine ⟨?_,?_,p*q,by positivity,mul_le_one₀ hp' hq hq',?_,?_⟩
  · intro x y h
    obtain ⟨e,f⟩ := List.append_inj (show a.raw.code x.1 ++ b.raw.code x.2 =
      a.raw.code y.1 ++ b.raw.code y.2 from h) (by rw [a.raw.size,a.raw.size])
    exact Prod.ext (ia e) (ib f)
  · change Fintype.card (a.U × b.U) = 2^(a.raw.len+b.raw.len)
    rw [Fintype.card_prod, ca,cb,pow_add]
  · change 1 - p*q ≤ ((a.cost+b.cost : ℕ) : ℝ) / (2:ℝ)^s
    rw [Nat.cast_add,add_div]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')]
  · intro f
    change (𝔼 w : a.U × b.U, if a.ok w.1 && b.ok w.2 then f (a.get w.1,b.get w.2) else 0) = _
    rw [← univ_product_univ,expect_product,← univ_product_univ,expect_product]
    have he (u : a.U) :
        (𝔼 v : b.U, if a.ok u && b.ok v then f (a.get u,b.get v) else 0) =
          if a.ok u then q * (𝔼 y, f (a.get u,y)) else 0 := by
      cases hh : a.ok u
      · simp
      · simpa using h2 (fun y => f (a.get u,y))
    simp only [he]
    rw [h1 (fun x => q * (𝔼 y, f (x,y))), ← mul_expect,mul_assoc]

lemma repeatSuccess {a : Roll X} {p : ℝ}
    (h1 : ∀ f : X → ℝ, (𝔼 w : a.U, if a.ok w then f (a.get w) else 0) = p * (𝔼 x, f x))
    (k : ℕ) (f : (Fin k → X) → ℝ) :
    (𝔼 w : Fin k → a.U, if ∀ j, a.ok (w j) = true then f (fun j => a.get (w j)) else 0) =
      p^k * (𝔼 x, f x) := by
  induction k with
  | zero =>
    have he {T : Type} [Fintype T] [inst : Fintype (Fin 0 → T)] (g : (Fin 0 → T) → ℝ) : (𝔼 x, g x) = g Fin.elim0 := by
      simpa using (expect_congr (s:=univ) (f:=g) (g:=fun _ => g Fin.elim0) rfl
        (fun x _ => congrArg g (Subsingleton.elim ..)))
    have hh (w : Fin 0 → a.U) : (if ∀ j, a.ok (w j) = true then f (fun j => a.get (w j)) else 0) = f Fin.elim0 := by
      rw [if_pos (by simp)]
      exact congrArg f (Subsingleton.elim ..)
    simp only [hh, Fintype.expect_const, pow_zero, one_mul]
    exact (he (T:=X) (inst:=Pi.instFintype) f).symm
  | succ k ih =>
    have hs {T : Type} [Fintype T] (g : (Fin (k+1) → T) → ℝ) :
        (𝔼 x, g x) = 𝔼 x, 𝔼 y : Fin k → T, g (Fin.cons x y) := by
      rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => T)).symm g
        (fun p => g (Fin.cons p.1 p.2)) (fun x => by simp [Fin.consEquiv]),
        ← univ_product_univ,expect_product]
    rw [hs,hs,pow_succ',mul_assoc, mul_expect]
    have he (u : a.U) (v : Fin k → a.U) :
        (fun j => a.get (Fin.cons (α := fun _ => a.U) u v j)) = Fin.cons (α := fun _ : Fin (k+1) => X) (a.get u) (fun j => a.get (v j)) := by
      funext j; cases j using Fin.cases <;> simp
    simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,he]
    rw [← h1 (fun x => p ^ k * (𝔼 y, f (Fin.cons x y)))]
    apply expect_congr rfl
    intro x _
    by_cases hx : a.ok x = true
    · simpa only [hx, true_and,if_true] using ih (fun y => f (Fin.cons (a.get x) y))
    · simp [hx]

lemma Good.vec {a : Roll X} (ha : Good s a) (k : ℕ) : Good s (a.vec k) := by
  obtain ⟨ia,ca,p,hp,hp',p0,h1⟩ := ha
  refine ⟨?_,?_,p^k,by positivity,pow_le_one₀ hp hp',?_,?_⟩
  · intro x y h
    change join (fun i => a.raw.code (x i)) = join (fun i => a.raw.code (y i)) at h
    rw [join_eq,join_eq] at h
    funext i
    exact ia (by rw [← Blocks.block_flatten (fun i => a.raw.code (x i)) (fun i => a.raw.size _) i,
      h, Blocks.block_flatten (fun i => a.raw.code (y i)) (fun _ => a.raw.size _) i])
  · change Fintype.card (Fin k → a.U) = 2^(k*a.raw.len)
    rw [Fintype.card_fun,Fintype.card_fin,ca,← pow_mul,mul_comm]
  · change _ ≤ ((k*a.cost : ℕ) : ℝ) / (2:ℝ)^s
    rw [Nat.cast_mul,mul_div_assoc]
    have h := one_add_mul_le_pow (show -2 ≤ p - 1 by linarith) k
    rw [show 1+(p-1)=p by ring] at h
    nlinarith [mul_le_mul_of_nonneg_left p0 (Nat.cast_nonneg (α:=ℝ) k)]
  · intro f
    have h := repeatSuccess (a:=a) h1 k f
    refine Eq.trans ?_ h
    apply expect_congr rfl
    intro w _
    simp only [Roll.vec,decide_eq_true_eq]
end Roll
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 1200000

variable {α β : Type} {i : α → Bits} {n k m : α → ℕ}

theorem vecCode {n : ℕ} (x : Vec n) : (bw.vec n).code x = List.ofFn x := by
  change join (fun j => [x j]) = _
  rw [join_eq,Blocks.flatten, List.ofFn_eq_map,List.ofFn_eq_map]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons,ih,List.singleton_append]

theorem feedSplit {x y : α → Bits} (h : R i (fun a => feed (x a) (y a))) :
    R i x ∧ R i y :=
  (R.rest (n := fun a => (x a).length) (x := fun a => x a ++ y a) h).split
    (R.first (n := fun a => (x a).length) (x := fun a => x a ++ y a) h) (fun _ => rfl)

theorem sampleSize (F : FunEns) (h : HashFamily) (n : ℕ) (x : Sample n (h.keyLen n)) (b : Bool) :
    (sampleRow F h n x b).length = rowLen F h n := by
  have he (l : Bits) (k : ℕ) : (padTo l k).length = k := by
    simp only [padTo, List.length_append, List.length_replicate, List.length_take]
    omega
  simp only [sampleRow, List.length_append, he, index_len, List.length_ofFn, List.length_cons,
    rowLen,preLen]
  omega

theorem sampleSplit {s : α → ℕ} (x : (a : α) → Sample (n a) (s a))
    (hn : N i n) (hs : N i s) (hx : R i (fun a => (dataWire (n a) (s a)).code (x a))) :
    R i (fun a => List.ofFn (x a).1) ∧ R i (fun a => indexBits (x a).2.1) ∧
    R i (fun a => List.ofFn (x a).2.2.1) ∧ R i (fun a => List.ofFn (x a).2.2.2) := by
  have he : R i (fun a => List.ofFn (x a).1 ++ (indexBits (x a).2.1 ++
      (List.ofFn (x a).2.2.1 ++ List.ofFn (x a).2.2.2))) := by
    refine hx.congr ?_
    intro a
    simp only [dataWire,Wire.prod,vecCode]
    rfl
  have h := he.split hn (fun _ => List.length_ofFn)
  have h' := h.2.split hn (fun _ => index_len _)
  exact ⟨h.1,h'.1,h'.2.split hs (fun _ => List.length_ofFn)⟩

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 1200000

variable {α : Type} {i : α → Bits} {n k m : α → ℕ}

theorem xorAnswer {x : α → Bits} {c f : α → Bool}
    (hx : R i x) (hc : R i (fun a => [c a])) (hf : R i (fun a => [f a])) :
    R i (fun a => [((x a == [true]) == c a) ^^ f a]) := by
  have h := (hx.wordTest [true]).num.eq (Test.singleton hc).num
  have h' := (h.num.eq (Test.singleton hf).num).not
  refine (R.ite h' (R.const i [true]) (R.const i [false])).congr ?_
  intro a
  by_cases hx : x a = [true] <;> cases c a <;> cases f a <;> simp [hx]

theorem actualTest (F : FunEns) (h hp : HashFamily) (A : Adv) (flip : α → Bool)
    (hhp : hp.PTime)
    (hin : ∀ a, hp.inLen (n a) = k a) (hout : ∀ a, hp.outLen (n a) = m a)
    (hn : N i n) (hk : N i k) (hm : N i m) (hf : R i (fun a => [flip a]))
    (hd : N i (fun a => preLen F h (n a)))
    (f : (a : α) → Fin (k a) → Bits) (hs : ∀ a j, (f a j).length = rowLen F h (n a))
    (v : (a : α) → Aux (hp.keyLen (n a)) (m a) (A.coins (n a)))
    (hv : R i (fun a => join (f a) ++ (auxWire (hp.keyLen (n a)) (m a)
      (A.coins (n a))).code (v a))) :
    R i (fun a => [(world F h hp A (n a) (k a) (m a) (flip a)).test (f a) (v a)]) := by
  let D := fun a => preLen F h (n a)
  have hhpout : N i (fun a => hp.outLen (n a)) := hm.congr fun a => (hout a).symm
  have hkey := hn.keyLen hhp hhpout
  have hl := (hd.add (N.const _ 1)).add hn
  have hS := hv.split (hk.mul hl) (fun a => join_len _ (hs a))
  have hv' : R i (fun a => [(v a).1] ++ (List.ofFn (v a).2.1 ++
      (List.ofFn (v a).2.2.1 ++ List.ofFn (v a).2.2.2))) :=
    hS.2.congr (by intro a; simp only [auxWire,Wire.prod,vecCode];rfl)
  have hV := hv'.split (N.const _ 1) (fun _ => rfl)
  have hK := hV.2.split hkey (fun _ => List.length_ofFn)
  have hM := hK.2.split hm (fun _ => List.length_ofFn)
  have hF := R.chunk (g := f) hS.1 hl hs
  have hnlt (p : Row k) : D p.1 < (f p.1 p.2).length := by
    rw [hs]; unfold rowLen D; omega
  have hbits : R i (fun a => List.ofFn (fun j => (f a j).getD (D a) false)) := by
    refine R.ofFn (f := fun a j => (f a j).getD (D a) false) hk
      ((hF.bit (hd.lift k) hnlt).congr ?_)
    intro p
    simp [List.getD,D, hnlt p]
  have hh := R.hash hn hhp hhpout hK.1 hbits (fun _ => List.length_ofFn)
    (fun a => by rw [List.length_ofFn,hin])
  have hz := R.ite (Test.singleton hV.1) hh.1 hM.1
  have hzpad := hz.pad hhpout (fun a => by
    split
    · exact (hh.2 a).le
    · rw [List.length_ofFn,hout])
  have hpre := R.flat (f := fun a j => (f a j).take (D a)) hk
    (hF.take (hd.lift k) (fun p => (hnlt p).le))
  have hpost := R.flat (f := fun a j => (f a j).drop (D a+1)) hk
    (hF.drop ((hd.add (N.const _ 1)).lift k))
  have hpad := hK.1.pad hkey (fun _ => List.length_ofFn.le)
  have houtp := ((hzpad.append hpre).append hpad).append hpost
  refine (xorAnswer ((hn.encA hm (houtp.append hM.2)).run A.polyTime) hV.1 hf).congr ?_
  intro a
  cases hc : (v a).1 <;> simp only [world,hc,Bool.false_eq_true,if_false,if_true] <;> rfl

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 2000000

variable {α : Type} {i : α → Bits} {n k m t r u : α → ℕ} [∀ a, NeZero (t a)]

theorem execWorld (F : FunEns) (h hp : HashFamily) (A : Adv)
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hhp : hp.PTime) (hpin : ∀ a, hp.inLen (n a) = k a)
    (hpout : ∀ a, hp.outLen (n a) = m a)
    (flip : α → Bool) (init : (a : α) → Sample (n a) (h.keyLen (n a)))
    (y : α → Bits) (j : (a : α) → Fin (k a))
    (z : (a : α) → Fin (k a) → Tape (Sample (n a) (h.keyLen (n a)))
      (Aux (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a) (t a) (r a))
    (w : (a : α) → Env (Sample (n a) (h.keyLen (n a)))
      (Aux (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a))
    (hpos : ∀ a, 1 ≤ n a) (hn : N i n) (hk : N i k) (hm : N i m)
    (ht : N i t) (hr : N i r) (hu : N i u) (hc : N i (fun a => A.coins (n a)))
    (hflip : R i (fun a => [flip a]))
    (hinit : R i (fun a => (dataWire (n a) (h.keyLen (n a))).code (init a)))
    (hy : R i y) (hyl : ∀ a, (y a).length = rowLen F h (n a))
    (hj : N i (fun a => (j a).val))
    (hz : R i (fun a => ((tapeWire (dataWire (n a) (h.keyLen (n a)))
      (auxWire (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a) (t a) (r a)).vec (k a)).code (z a)))
    (hw : R i (fun a => (envWire (dataWire (n a) (h.keyLen (n a)))
      (auxWire (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a)).code (w a))) :
    R i (fun a => [probe (world F h hp A (n a) (k a) (m a) (flip a)) (j a)
      (path (world F h hp A (n a) (k a) (m a) (flip a)) (u a) (init a) (z a) (j a).val)
      (y a) (w a)]) := by
  let D := fun a => dataWire (n a) (h.keyLen (n a))
  let U := fun a => auxWire (hp.keyLen (n a)) (m a) (A.coins (n a))
  let G := fun a => world F h hp A (n a) (k a) (m a) (flip a)
  have ho : N i (fun a => h.outLen (n a)) :=
    (hn.add ((N.const _ 2).mul hn).clog).congr (fun a => (hout _ (hpos a)).symm)
  have hs := hn.keyLen hh ho
  have hsp := hn.keyLen hhp (hm.congr fun a => (hpout a).symm)
  have one := N.const i 1
  have hD : N i (fun a => (D a).len) :=
    (hn.mul one).add (hn.add ((hs.mul one).add (hn.mul one)))
  have hU : N i (fun a => (U a).len) :=
    one.add ((hsp.mul one).add ((hm.mul one).add (hc.mul one)))
  have hd : N i (fun a => preLen F h (n a)) := (((hn.param hF.2.1).add ho).add hn).add hs
  have hl : N i (fun a => rowLen F h (n a)) := (hd.add one).add hn
  refine execGame D U G init y j z w hD hU hk ht hr hu hl
    hinit hy hyl hj hz hw ?_ ?_ (fun _ _ _ => sampleSize ..) ?_
  · let P := Σ a, Sample (n a) (h.keyLen (n a))
    let I := fun p : P => feed (i p.1) ((D p.1).code p.2)
    have he := feedSplit (R.input I)
    have hn' := onNat hn (fun p : P => p.1) he.1
    have hx := sampleSplit (fun p : P => p.2) hn' (onNat hs _ he.1) he.2
    exact R.ip hn' hx.1 hx.2.2.2
  · let P := Σ a, Sample (n a) (h.keyLen (n a)) × Bool
    let I := fun p : P => feed (i p.1) ((D p.1).code p.2.1 ++ [p.2.2])
    have he := feedSplit (R.input I)
    have hn' := onNat hn (fun p : P => p.1) he.1
    have hb := he.2.split (onNat hD _ he.1) (fun p => (D p.1).size _)
    have hx := sampleSplit (fun p : P => p.2.1) hn' (onNat hs _ he.1) hb.1
    have hrow := makeRow F hf hF h hh hin hout hn' (fun p => hpos p.1)
      (fun p => p.2.1.1) (fun p => p.2.1.2.1) (fun p => p.2.1.2.2.1) hx.1 hx.2.1 hx.2.2.1
    refine (hrow.append (hb.2.append hx.2.2.2)).congr ?_
    intro p
    simp only [G,world,sampleRow,fPrime64,padTo,List.length_ofFn,
      Nat.sub_self,List.replicate_zero,List.append_nil,List.singleton_append,
      List.take_of_length_le (List.length_ofFn.le)]
  · let P := Σ a, {f : Fin (k a) → Bits // ∀ j, (f j).length = rowLen F h (n a)} ×
        Aux (hp.keyLen (n a)) (m a) (A.coins (n a))
    let I := fun p : P => feed (i p.1) (join p.2.1.val ++ (U p.1).code p.2.2)
    let q := fun p : P => p.1
    have he := feedSplit (R.input I)
    exact actualTest F h hp A (fun p : P => flip p.1) hhp
      (fun p => hpin p.1) (fun p => hpout p.1)
      (onNat hn q he.1) (onNat hk q he.1) (onNat hm q he.1)
      (hflip.bind q he.1) (onNat hd q he.1)
      (fun p => p.2.1.val) (fun p => p.2.1.property) (fun p => p.2.2) he.2

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes
open scoped Classical
set_option maxHeartbeats 2000000

def zeroSample (n r : ℕ) [NeZero n] : Sample n r :=
  ((fun _ => false),0,(fun _ => false),(fun _ => false))

variable {α : Type} {i : α → Bits} {n k m t r u : α → ℕ} [∀ a, NeZero (t a)] [∀ a, NeZero (n a)]

theorem worldPT (F : FunEns) (h hp : HashFamily) (A : Adv)
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hhp : hp.PTime) (hpin : ∀ a, hp.inLen (n a) = k a)
    (hpout : ∀ a, hp.outLen (n a) = m a)
    (flip : α → Bool)
    (y : α → Bits) (j : (a : α) → Fin (k a))
    (z : (a : α) → Fin (k a) → Tape (Sample (n a) (h.keyLen (n a)))
      (Aux (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a) (t a) (r a))
    (w : (a : α) → Env (Sample (n a) (h.keyLen (n a)))
      (Aux (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a))
    (hpos : ∀ a, 1 ≤ n a) (hn : N i n) (hk : N i k) (hm : N i m)
    (ht : N i t) (hr : N i r) (hu : N i u) (hc : N i (fun a => A.coins (n a)))
    (hflip : R i (fun a => [flip a]))
    (hy : R i y) (hyl : ∀ a, (y a).length = rowLen F h (n a))
    (hj : N i (fun a => (j a).val))
    (hz : R i (fun a => ((tapeWire (dataWire (n a) (h.keyLen (n a)))
      (auxWire (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a) (t a) (r a)).vec (k a)).code (z a)))
    (hw : R i (fun a => (envWire (dataWire (n a) (h.keyLen (n a)))
      (auxWire (hp.keyLen (n a)) (m a) (A.coins (n a))) (k a)).code (w a))) :
    R i (fun a => [probe (world F h hp A (n a) (k a) (m a) (flip a)) (j a)
      (path (world F h hp A (n a) (k a) (m a) (flip a)) (u a) (zeroSample (n a) (h.keyLen (n a))) (z a) (j a).val)
      (y a) (w a)]) := by
  refine execWorld F h hp A hf hF hh hin hout hhp hpin hpout flip
    (fun a => zeroSample (n a) (h.keyLen (n a))) y j z w
    hpos hn hk hm ht hr hu hc hflip ?_ hy hyl hj hz hw
  have ho : N i (fun a => h.outLen (n a)) :=
    (hn.add ((N.const _ 2).mul hn).clog).congr (fun a => (hout _ (hpos a)).symm)
  have hs := hn.keyLen hh ho
  have hj := (R.const i [false]).append ((hn.sub (N.const _ 1)).repeatFalse)
  refine (hn.repeatFalse.append (hj.append (hs.repeatFalse.append hn.repeatFalse))).congr ?_
  intro a
  simp only [dataWire,Wire.prod,vecCode,zeroSample,finWire,indexBits,Fin.val_zero,
    List.ofFn_const, Nat.sub_zero,List.replicate_zero,List.nil_append]
end HILL.PRG.Stage
namespace HILL.PRG.Realizes
open scoped Classical
set_option maxHeartbeats 900000

variable {α : Type} {i : α → Bits} {x y : α → ℕ}

theorem N.pair (hx : N i x) (hy : N i y) : N i (fun a => Nat.pair (x a) (y a)) := by
  refine R.congr (R.ite (hy.le hx).not ((hy.mul hy).add hx).word
    (((hx.mul hx).add hx).add hy).word) ?_
  intro a
  simp only [Nat.pair,not_le]
  split <;> rfl

theorem N.unpair (hp : N i (fun a => Nat.pair (x a) (y a))) :
    N i x ∧ N i y := by
  let K := fun a => Nat.pair (x a) (y a) + 1
  let T := fun p : Row K => K p.1
  have hk : N i K := hp.add (N.const _ 1)
  have hj := (N.index i K).lift T
  have hu := N.index (rowIn i K) T
  have he := (hp.lift K).lift T
  have bx (a : α) : x a < K a := Nat.lt_succ_of_le (Nat.left_le_pair ..)
  have by' (a : α) : y a < K a := Nat.lt_succ_of_le (Nat.right_le_pair ..)
  constructor
  · let P := fun a (j v : Fin (K a)) => Nat.pair j.val v.val = Nat.pair (x a) (y a)
    have ht := Test.ex (p := fun p v => P p.1 p.2 v) (hk.lift K) ((hj.pair hu).eq he)
    refine N.select (P := fun a j => ∃ v, P a j v) hk ht bx ?_
    intro a j
    exact ⟨fun ⟨_,hv⟩ => (Nat.pair_eq_pair.mp hv).1,
      fun hj => ⟨⟨_,by' a⟩, Nat.pair_eq_pair.mpr ⟨hj,rfl⟩⟩⟩
  · let P := fun a (j v : Fin (K a)) => Nat.pair v.val j.val = Nat.pair (x a) (y a)
    have ht := Test.ex (p := fun p v => P p.1 p.2 v) (hk.lift K) ((hu.pair hj).eq he)
    refine N.select (P := fun a j => ∃ v, P a j v) hk ht by' ?_
    intro a j
    exact ⟨fun ⟨_,hv⟩ => (Nat.pair_eq_pair.mp hv).2,
      fun hj => ⟨⟨_,bx a⟩, Nat.pair_eq_pair.mpr ⟨rfl,hj⟩⟩⟩
end HILL.PRG.Realizes
namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000
open Realizes
open scoped Classical
set_option synthInstance.maxSize 4096

private theorem terminal_mean {B U Y C : Type} [Fintype B] [Fintype U] [Fintype Y] [Fintype C]
    [Nonempty B] [Nonempty U] [Nonempty Y] [Nonempty C]
    (Z : B → U → Bits) (Z' : Y → Bits) (pay : Bits → U → C → ℝ) :
    (𝔼 b, 𝔼 v : Bool × U × Y × C, if v.1 then pay (Z b v.2.1) v.2.1 v.2.2.2
      else 1 - pay (Z' v.2.2.1) v.2.1 v.2.2.2) =
    ((𝔼 b, 𝔼 u, 𝔼 c, pay (Z b u) u c) + (1 - (𝔼 y, 𝔼 u, 𝔼 c, pay (Z' y) u c))) / 2 := by
  have he (f : Bool → ℝ) : (𝔼 b, f b) = (f true + f false) / 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  rw [expect_comm]
  simp only [← univ_product_univ, expect_product, he, Bool.false_eq_true, if_false, if_true,
    Fintype.expect_const, expect_sub_distrib]
  congr 2
  · conv_lhs => enter [2,u]; rw [expect_comm]
    rw [expect_comm]
  · congr 1; rw [expect_comm]

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000
open Realizes
open scoped Classical
set_option synthInstance.maxSize 4096

private def terminal_head (F : FunEns) (h : HashFamily) (n : ℕ) (x : Sample n (h.keyLen n)) :=
  padTo (F.f 0 n (List.ofFn x.1)) (F.ℓ n) ++
    padTo ((h.eval n (List.ofFn x.2.2.1) (List.ofFn x.1)).take
      (x.2.1.val + Nat.clog 2 (2*n))) (h.outLen n) ++
    indexBits x.2.1 ++ List.ofFn x.2.2.1

private lemma terminal_size (F : FunEns) (h : HashFamily) (n : ℕ) (x : Sample n (h.keyLen n)) :
    (terminal_head F h n x).length = preLen F h n := by
  have he (l : Bits) (k : ℕ) : (padTo l k).length = k := by
    simp only [padTo, List.length_append, List.length_replicate, List.length_take]
    omega
  simp only [terminal_head, List.length_append, he, index_len, List.length_ofFn, preLen]

private def terminal_pay (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ) (flip : Bool)
    (a : Hist (Sample n (h.keyLen n)) k) (z : Bits) (u : Vec (hp.keyLen n)) (c : Vec (A.coins n)) :=
  let out := padTo z (hp.outLen n) ++ join (fun i => terminal_head F h n (a i).2) ++
      padTo (List.ofFn u) (hp.keyLen n) ++ join (fun i => List.ofFn (a i).2.2.2.2)
  (A.run (encAdvice n m (out ++ List.ofFn c)) == [true]) ^^ flip

private lemma terminal_play (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ) (flip : Bool)
    (a : Hist (Sample n (h.keyLen n)) k)
    (w : Env (Sample n (h.keyLen n)) (Aux (hp.keyLen n) m (A.coins n)) k) :
    val (play (world F h hp A n k m flip) k a w) =
    let v := w.2.2
    let b := fun i => if (a i).1 then w.2.1 i else sampleBit (a i).2
    let pay := terminal_pay F h hp A n k m flip a
    if v.1 then val (pay (hp.eval n (List.ofFn v.2.1) (List.ofFn b)) v.2.1 v.2.2.2)
    else 1 - val (pay (List.ofFn v.2.2.1) v.2.1 v.2.2.2) := by
  let b := fun i => if (a i).1 then w.2.1 i else sampleBit (a i).2
  let row := rows (world F h hp A n k m flip) k a w
  have he (i : Fin k) : row i = terminal_head F h n (a i).2 ++ (b i :: List.ofFn (a i).2.2.2.2) := by
    simp only [row, rows, if_pos i.isLt]
    rfl
  have hbits (i) : (row i).getD (preLen F h n) false = b i := by
    rw [he, List.getD_append_right _ _ _ _ (terminal_size F h n (a i).2).le, terminal_size, Nat.sub_self]
    rfl
  have hhead (i) : (row i).take (preLen F h n) = terminal_head F h n (a i).2 := by
    rw [he, List.take_left' (terminal_size ..)]
  have htail (i) : (row i).drop (preLen F h n + 1) = List.ofFn (a i).2.2.2.2 := by
    rw [he, ← List.drop_drop, List.drop_left' (terminal_size ..)]
    rfl
  change val ((world F h hp A n k m flip).test row w.2.2) = _
  simp only [world, hbits, hhead, htail, terminal_pay]
  cases hx : w.2.2.1 <;> simp only [Bool.false_eq_true, if_false, if_true]
  · generalize (A.run _ == [true]) = ok
    cases ok <;> cases flip <;> norm_num [val]
  · simp [b]

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000
open Realizes
open scoped Classical
set_option synthInstance.maxSize 4096

private lemma terminal_pot (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ)
    (flip : Bool) [NeZero n] (hhp : hp.IsUniversal)
    (hi : hp.inLen n = k) (ho : hp.outLen n = m)
    (a : Hist (Sample n (h.keyLen n)) k)
    (ha : m + 2*n ≤ (univ.filter fun i => (a i).1 = true).card) :
    pot (world F h hp A n k m flip) k a ≤ 1/2 + 1/(2:ℝ)^n := by
  let pay := fun z u c => val (terminal_pay F h hp A n k m flip a z u c)
  let mask := fun i => (a i).1
  let fixed := fun i => sampleBit (a i).2
  let Z := fun (b : Vec k) (u : Vec (hp.keyLen n)) =>
    hp.eval n (List.ofFn u) (List.ofFn fun i => if mask i then b i else fixed i)
  have he : pot (world F h hp A n k m flip) k a =
      (𝔼 b : Vec k, 𝔼 v : Aux (hp.keyLen n) m (A.coins n),
        if v.1 then pay (Z b v.2.1) v.2.1 v.2.2.2
        else 1 - pay (List.ofFn v.2.2.1) v.2.1 v.2.2.2) := by
    unfold pot Env
    rw [← univ_product_univ, expect_product]
    trans (𝔼 _x : Fin k → Sample n (h.keyLen n),
      𝔼 b : Vec k, 𝔼 v : Aux (hp.keyLen n) m (A.coins n),
        if v.1 then pay (Z b v.2.1) v.2.1 v.2.2.2
        else 1 - pay (List.ofFn v.2.2.1) v.2.1 v.2.2.2)
    · apply expect_congr rfl
      intro x _
      rw [← univ_product_univ, expect_product]
      apply expect_congr rfl
      intro b _
      apply expect_congr rfl
      intro v _
      exact terminal_play F h hp A n k m flip a (x,b,v)
    · exact Fintype.expect_const _
  rw [he, terminal_mean Z (fun y : Vec m => List.ofFn y) pay]
  have hh := endHash hp hhp n k m hi ho mask fixed ha
    (fun z u => 𝔼 c, pay z u c) (fun z u => mean_bounds (fun _ => val_bounds _))
  have hh' : (𝔼 b, 𝔼 u, 𝔼 c, pay (Z b u) u c) -
      (𝔼 y : Vec m, 𝔼 u, 𝔼 c, pay (List.ofFn y) u c) ≤ 1 / (2:ℝ)^n :=
    (abs_le.mp hh).2
  linarith only [hh', show (0:ℝ) ≤ 1 / (2:ℝ)^n by positivity]

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000
open Realizes
open scoped Classical
set_option synthInstance.maxSize 4096

theorem terminal (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ)
    (flip : Bool) [NeZero n] (init : Sample n (h.keyLen n)) {t r u : ℕ} [NeZero t] [NeZero r]
    (hhp : hp.IsUniversal) (hi : hp.inLen n = k) (ho : hp.outLen n = m)
    (hk : 125*n^3 ≤ k) (ht : k ≤ t) (hu : u ≤ t)
    (hq : |p64 F n - (u:ℝ)/t| ≤ 1 / (t:ℝ))
    (hm : m = Nat.floor ((k:ℝ)*p64 F n - 2*(k:ℝ)^((2:ℝ)/3)))
    (hpos : 1/(n:ℝ) ≤ p64 F n) :
    drift t r (world F h hp A n k m flip) u init k ≤ 1/2 + (Real.exp (-(n:ℝ)) + 1/(2:ℝ)^n) := by
  let X := Sample n (h.keyLen n)
  let V := Aux (hp.keyLen n) m (A.coins n)
  let G := world F h hp A n k m flip
  let bad := fun z : Fin k → Tape X V k t r =>
    if (univ.filter fun i => mark u (z i).1 = true).card < m + 2*n then (1:ℝ) else 0
  have hh : (𝔼 z, bad z) ≤ Real.exp (-(n:ℝ)) :=
    marks (X:=X) (V:=V) (r:=r) (Nat.pos_of_ne_zero (NeZero.ne n)) hk ht hu (p64 F n) hq hm hpos
  have hb (z : Fin k → Tape X V k t r) :
      pot G k (path G u init z k) ≤ (1/2 + 1/(2:ℝ)^n) + bad z := by
    unfold bad
    split_ifs with hbad
    · have ha : pot G k (path G u init z k) ≤ 1 :=
        (mean_bounds (fun _ => val_bounds _)).2
      exact ha.trans (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]
      apply terminal_pot F h hp A n k m flip hhp hi ho
      simp only [marked G u init z _ k (Fin.isLt _)]
      exact le_of_not_gt hbad
  unfold drift
  refine (expect_le_expect (fun z _ => hb z)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  linarith only [hh]

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Realizes Finset
open scoped Classical
lemma bitJoin {n : ℕ} (f : Vec n) : (bw.vec n).code f = List.ofFn f := by
  change (List.finRange n).flatMap (fun j => [f j]) = _
  rw [List.ofFn_eq_map]
  induction List.finRange n with
  | nil => rfl
  | cons b l ih => simp [ih]
namespace Roll
noncomputable def fin (m s : ℕ) [NeZero m] : Roll (Fin m) :=
  ⟨Vec (fw m s), bw.vec (fw m s), drawFin m s,okFin m s,1⟩
lemma goodFin (m s : ℕ) [NeZero m] : Good s (fin m s) := by
  obtain ⟨p,lo,hi,he⟩ := drawFin_uniform m s
  refine ⟨?_,?_,p,?_,hi,?_,he⟩
  · intro x y h
    change (bw.vec (fw m s)).code x = (bw.vec (fw m s)).code y at h
    exact List.ofFn_injective ((bitJoin (n:=fw m s) x).symm.trans (h.trans (bitJoin (n:=fw m s) y)))
  · change Fintype.card (Fin (fw m s) → Bool) = 2^(fw m s * 1)
    simp
  · have : 1/(2:ℝ)^s ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  · change 1 - p ≤ ((1:ℕ):ℝ) / (2:ℝ)^s
    rw [Nat.cast_one]
    linarith

variable {α : Type} {i : α → Bits} {X Y : α → Type}
structure PT (i : α → Bits) (D : (a : α) → Roll (X a)) (A : (a : α) → Wire (X a)) : Prop where
  length : N i (fun a => (D a).raw.len)
  run : ∀ {β : Type} (f : β → α) {o : β → Bits}, R o (fun b => i (f b)) →
    ∀ w : (b : β) → (D (f b)).U, R o (fun b => (D (f b)).raw.code (w b)) →
    R o (fun b => (A (f b)).code ((D (f b)).get (w b))) ∧
    Test o (fun b => (D (f b)).ok (w b) = true)
end Roll
end HILL.PRG.Stage
namespace HILL.PRG.Stage.Roll
open Realizes
open scoped Classical
variable {α : Type} {i : α → Bits} {X Y : α → Type}
  {D : (a : α) → Roll (X a)} {A : (a : α) → Wire (X a)}
  {E : (a : α) → Roll (Y a)} {B : (a : α) → Wire (Y a)}
lemma PT.prod (ha : PT i D A) (hb : PT i E B) :
    PT i (fun a => (D a).prod (E a)) (fun a => (A a).prod (B a)) := by
  refine ⟨ha.length.add hb.length,?_⟩
  intro β f o hi w hw
  change R o (fun b => (D (f b)).raw.code (w b).1 ++ (E (f b)).raw.code (w b).2) at hw
  obtain ⟨h1,h2⟩ := hw.split (n:=fun b => (D (f b)).raw.len) (ha.length.word.bind f hi)
    (fun b => (D (f b)).raw.size _)
  obtain ⟨x1,p1⟩ := ha.run f hi (fun b => (w b).1) h1
  obtain ⟨x2,p2⟩ := hb.run f hi (fun b => (w b).2) h2
  exact ⟨x1.append x2,(p1.and p2).congr (fun b => (Bool.and_eq_true ..).symm.to_iff)⟩

lemma PT.vec {k : α → ℕ} (ha : PT i D A) (hk : N i k) :
    PT i (fun a => (D a).vec (k a)) (fun a => (A a).vec (k a)) := by
  refine ⟨hk.mul ha.length,?_⟩
  intro β f o hi w hw
  let d := fun b => k (f b)
  have hd : N o d := hk.word.bind f hi
  change R o (fun b => join (fun j : Fin (d b) => (D (f b)).raw.code (w b j))) at hw
  have hc := hw.chunk (n:=fun b => (D (f b)).raw.len) (ha.length.word.bind f hi)
    (fun b j => (D (f b)).raw.size _)
  obtain ⟨x,p⟩ := ha.run (fun b : Row d => f b.1) (hi.lift d) (fun b => w b.1 b.2) hc
  refine ⟨R.flat (f:=fun b j => (A (f b)).code ((D (f b)).get (w b j))) hd x,?_⟩
  exact (Test.all (P:=fun b j => (D (f b)).ok (w b j) = true) hd p).congr
    (fun b => (decide_eq_true_iff ..).symm)

lemma ptBool (i : α → Bits) : PT i (fun _ => bool) (fun _ => bw) := by
  refine ⟨N.const i 1,?_⟩
  intro β f o hi w hw
  exact ⟨hw, Test.singleton (b:=fun _ => true) (R.const o [true])⟩
lemma ptFin {m s : α → ℕ} [∀ a, NeZero (m a)] (hm : N i m) (hs : N i s) :
    PT i (fun a => fin (m a) (s a)) (fun a => finWire (m a)) := by
  refine ⟨(fw_pt hm hs).mul (N.const i 1),?_⟩
  intro β f o hi w hw
  have h1 : N o (fun b => m (f b)) := hm.word.bind f hi
  have h2 : N o (fun b => s (f b)) := hs.word.bind f hi
  obtain ⟨hj,hp⟩ := drawFin_pt (w:=w) h1 h2 (hw.congr (fun b => bitJoin (n:=fw (m (f b)) (s (f b))) (w b)))
  exact ⟨(hj.word.append (R.const o [false])).append
    (((h1.sub hj).sub (N.const o 1)).repeatFalse),Test.singleton hp⟩
end HILL.PRG.Stage.Roll
namespace HILL.PRG.Stage
-- Polynomial pair bound adapted from kmehltretter82, Prove2Me 60ed1103-ce11-4840-9993-39c0c8f7a32d (Apache-2.0).
/-- A fixed pair of bounded integers still fits in polynomially many unary symbols. -/
theorem polyPair {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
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

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

theorem polyLe {p q : ℕ → ℕ} (hq : IsPoly q) (h : ∀ n, 1 ≤ n → p n ≤ q n) : IsPoly p := by
  obtain ⟨c,hc⟩ := hq
  refine ⟨max (p 0) c, fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_left _ _).trans (Nat.le_add_left _ _)
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hle : c ≤ max (p 0) c := le_max_right _ _
  exact (h n hn').trans ((hc n).trans (Nat.add_le_add
    (Nat.mul_le_mul hle (Nat.pow_le_pow_right hn' hle)) hle))

theorem polyAdd {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n + q n) := polyLe (polyPair hp hq) (fun _ _ => Nat.add_le_pair _ _)

theorem polyMul {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n * q n) := by
  apply polyLe (polyPair hp hq)
  intro n _
  have h := Nat.max_sq_add_min_le_pair (p n) (q n)
  exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
    (by rw [← sq]; omega)

theorem polyConst (c : ℕ) : IsPoly (fun _ => c) :=
  ⟨c, fun _ => Nat.le_add_left _ _⟩

theorem polyId : IsPoly (fun n => n) :=
  ⟨1, fun n => by simp⟩

theorem polyPow {p : ℕ → ℕ} (hp : IsPoly p) (d : ℕ) : IsPoly (fun n => p n ^ d) := by
  induction d with
  | zero => simpa using polyConst 1
  | succ d ih => simpa only [pow_succ] using polyMul ih hp

theorem polyParam {k : ℕ → ℕ} (hkpt : PTimeParam k) : IsPoly k := by
  obtain ⟨c, _, hc⟩ := hkpt.1
  refine polyLe (polyMul (polyConst c) (polyPow polyId c)) ?_
  intro n hn
  apply Nat.cast_le (α := ℝ) |>.mp
  simpa only [Nat.cast_mul, Nat.cast_pow] using (hc n hn).2

theorem polyKey {h : HashFamily} (hh : h.PTime) : IsPoly h.keyLen := hh.1

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Filter
-- Negligibility lemmas adapted from kmehltretter82, Prove2Me 60ed1103-ce11-4840-9993-39c0c8f7a32d (Apache-2.0).
private theorem paramExp (c : ℝ) (hc : 0 < c) :
    Negligible (fun n => Real.exp (-(n : ℝ) * c)) := by
  intro j
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) c hc
  simp_rw [Real.rpow_natCast, neg_mul, mul_comm c] at h
  have hSmall := (h.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hSmall
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ (pow_pos hnR _), mul_comm]
  simpa only [Function.comp_apply, neg_mul] using hN n (le_trans (le_max_right 1 N) hn)

private theorem paramMul : ∀ (q : ℕ → ℕ) (u : ℕ → ℝ), IsPoly q → Negligible u → Negligible (fun n => (q n : ℝ) * u n) := by
  intro q u hq hu j
  obtain ⟨c, hc⟩ := hq
  obtain ⟨N, hN⟩ := hu (j+c+1)
  refine ⟨max N (2*c+1), ?_⟩
  intro n hn
  have hN' : N ≤ n := (le_max_left _ _).trans hn
  have hn' : 2*c+1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hp : 0 < (n : ℝ) ^ j := pow_pos (by linarith) _
  have hqpow : (q n : ℝ) ≤ (n : ℝ) ^ (c+1) := by
    calc
      _ ≤ (c : ℝ) * (n : ℝ)^c + c := by exact_mod_cast hc n
      _ ≤ (c : ℝ) * (n : ℝ)^c + (c : ℝ) * (n : ℝ)^c :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnR)) _
      _ = (2 * (c : ℝ)) * (n : ℝ)^c := by ring
      _ ≤ (n : ℝ) * (n : ℝ)^c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*c ≤ n by omega)) (by positivity)
      _ = _ := by rw [pow_succ, mul_comm]
  change (q n : ℝ) * u n < 1 / (n : ℝ)^j
  by_cases h0 : q n = 0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact one_div_pos.mpr hp
  have hlt := mul_lt_mul_of_pos_left (hN n hN') (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0) : (0:ℝ) < q n)
  refine hlt.trans_le ((mul_le_mul_of_nonneg_right hqpow (by positivity)).trans_eq ?_)
  have hDen : (n : ℝ)^(j+c+1) = (n : ℝ)^j * (n : ℝ)^(c+1) := by
    exact (congrArg (fun i : ℕ => (n : ℝ)^i) (by omega : j+c+1 = j+(c+1))).trans (pow_add _ _ _)
  rw [hDen, mul_one_div]
  simpa only [one_mul] using
    mul_div_mul_right (1 : ℝ) ((n : ℝ)^j) (show (n : ℝ)^(c+1) ≠ 0 by positivity)

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

def param (k n d : ℕ) := (100*(k+1)*(n+1)^(d+1))^2

private lemma paramErr (k n d : ℕ) (hn : 0 < n) :
    2*(k:ℝ)*(2*err (param k n d) ((param k n d)^3)+1/(param k n d:ℝ)) ≤
      1/(n:ℝ)^(d+1) := by
  let y := (100:ℝ)*(k+1)*((n:ℝ)+1)^(d+1)
  have hy : 1 ≤ y := by
    unfold y
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp))
      (one_le_pow₀ (by simp))
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have ht : (param k n d:ℝ) = y^2 := by simp [param, y]
  have h1 : 2*err (param k n d) ((param k n d)^3) = 8 / y := by
    rw [err, Nat.cast_pow, ht, pow_right_comm y 2 3, Real.sqrt_sq (pow_nonneg hy0.le _), Real.sqrt_sq hy0.le]
    field_simp
    <;> ring
  rw [h1, ht]
  have h2 : 1/y^2 ≤ 1/y := one_div_le_one_div_of_le hy0 (by nlinarith)
  calc
    _ ≤ 2*(k:ℝ)*(8/y + 1/y) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    _ = 18*(k:ℝ)/y := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ hy0 (by positivity), one_mul]
      exact mul_le_mul (show 18*(k:ℝ) ≤ 100*((k:ℝ)+1) by linarith)
        (pow_le_pow_left₀ (by positivity) (by simp) _) (by positivity) (by positivity)

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000

open Filter
theorem asym (k : ℕ → ℕ) (hk : IsPoly k) (d : ℕ) (ν : ℕ → ℝ) (hν : Negligible ν) :
    ∀ᶠ n : ℕ in atTop, 2*(Real.exp (-(n:ℝ))+1/(2:ℝ)^n) +
      2*(k n:ℝ)*(2*ν n+(2*err (param (k n) n d) ((param (k n) n d)^3)+1/(param (k n) n d:ℝ))) <
      1/(n:ℝ)^d := by
  have he : ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)) < 1/(n:ℝ)^(d+1) := by
    simpa only [mul_one] using eventually_atTop.mpr (paramExp 1 one_pos (d+1))
  have h2 : ∀ᶠ n : ℕ in atTop, 1/(2:ℝ)^n < 1/(n:ℝ)^(d+1) := by
    simpa only [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
        one_div] using eventually_atTop.mpr (paramExp _ (Real.log_pos (by norm_num : (1:ℝ) < 2)) (d+1))
  have h3 : ∀ᶠ n : ℕ in atTop, (k n:ℝ)*ν n < 1/(n:ℝ)^(d+1) :=
    eventually_atTop.mpr (paramMul k ν hk hν (d+1))
  filter_upwards [he, h2, h3, eventually_ge_atTop 10] with n he' h2' h3' hn
  have hn' : 0 < n := by omega
  have h4 := paramErr (k n) n d hn'
  have h5 : 9*(1/(n:ℝ)^(d+1)) ≤ 1/(n:ℝ)^d := by
    rw [pow_succ, mul_one_div]
    field_simp
    exact_mod_cast (show 9 ≤ n by omega)
  linarith only [he',h2',h3',h4,h5]

end HILL.PRG.Stage

namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
-- Finite law identities adapted from kmehltretter82, Prove2Me 60ed1103-ce11-4840-9993-39c0c8f7a32d (Apache-2.0).
private theorem mem_cube_length (w : Bits) (n : ℕ) :
    w ∈ cube n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · intro hw
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

private theorem sum_lawOn_mul {α β : Type*} [DecidableEq β]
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

private theorem lawExp {α : Type} (S : Finset α) (f : α → Bits) {ℓ : ℕ}
    (h : ∀ x ∈ S, (f x).length = ℓ) (g : Bits → ℝ) :
    ∑ y ∈ cube ℓ, lawOn S f y * g y = 𝔼 x ∈ S, g (f x) := by
  rw [sum_lawOn_mul _ _ _ (fun x hx => (mem_cube_length _ _).mpr (h x hx)),expect_eq_sum_div_card]

private theorem padLenB (w : Bits) (m : ℕ) : (padTo w m).length = m := by
  simp only [padTo,List.length_append,List.length_take,List.length_replicate]
  omega

private theorem padExactB (m : ℕ) (v : Vec m) : padTo (List.ofFn v) m = List.ofFn v := by
  simp [padTo,List.take_of_length_le]

private theorem cubeExp (n : ℕ) (f : Bits → ℝ) :
    (𝔼 x ∈ cube n, f x) = 𝔼 x : Vec n, f (List.ofFn x) :=
  expect_image List.ofFn_injective.injOn

private theorem prodExp {X V : Type} [Fintype X] [Fintype V] (f : X × V → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ, expect_product]

private theorem cubePos (n : ℕ) : 0 < (cube n).card :=
  card_pos.mpr ⟨List.ofFn (fun _ : Fin n => false),
    (mem_cube_length _ _).mpr List.length_ofFn⟩

private theorem cardTB (F : FunEns) (n : ℕ) [NeZero n] :
    (cube n).card ≤ (T64 F n).card :=
  card_le_card_of_injOn (fun x => (x,0)) (fun x hx => by
    change (x,0) ∈ T64 F n
    simp [T64,show x ∈ cube n from hx]) (fun _ _ _ _ h => congrArg Prod.fst h)

theorem p64_lower (F : FunEns) (n : ℕ) [NeZero n] : 1 / (n:ℝ) ≤ p64 F n := by
  have h : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hc : (0:ℝ) < (cube n).card := by exact_mod_cast cubePos n
  unfold p64
  push_cast
  rw [div_le_div_iff₀ h (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cardTB F n) h.le

private abbrev Item (n _r : ℕ) := ((Bits × Fin n) × Bits) × Bits
private def reprB {n r : ℕ} (x : Sample n r) : Item n r :=
  (((List.ofFn x.1,x.2.1),List.ofFn x.2.2.1),List.ofFn x.2.2.2)

private theorem hiddenExp (F : FunEns) (n r : ℕ) [NeZero n] (f : Item n r → ℝ) :
    (𝔼 x : Sample n r, if hidden F n r x then f (reprB x) else 0) =
    p64 F n * (𝔼 y ∈ (T64 F n ×ˢ cube r) ×ˢ cube n, f y) := by
  have hp : (0:ℝ) < (T64 F n).card := by
    exact_mod_cast (cubePos n).trans_le (cardTB F n)
  have hr : (cube r).Nonempty := card_pos.mp (cubePos _)
  have hn : (cube n).Nonempty := card_pos.mp (cubePos _)
  let g (p : Bits × Fin n) := 𝔼 u ∈ cube r, 𝔼 y ∈ cube n, f ((p,u),y)
  have ht : (𝔼 p ∈ cube n ×ˢ univ, if p ∈ T64 F n then g p else 0) =
      p64 F n * (𝔼 p ∈ T64 F n, g p) := by
    have hf : (cube n ×ˢ univ).filter (fun p => p ∈ T64 F n) = T64 F n := by
      ext p; simp [T64]
    rw [expect_eq_sum_div_card,← sum_filter,hf,expect_eq_sum_div_card,p64,
      card_product,card_univ,Fintype.card_fin]
    field_simp
  rw [expect_product,expect_product]
  refine Eq.trans ?_ ht
  rw [expect_product,cubeExp]
  simp only [prodExp,hidden,reprB]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro j _
  by_cases h : (List.ofFn x,j) ∈ T64 F n
  · simp only [h,if_true,g,cubeExp]
  · simp [h]
theorem mass_hidden (F : FunEns) (n r : ℕ) [NeZero n] : mass (hidden F n r) = p64 F n := by
  have ht : ((T64 F n ×ˢ cube r) ×ˢ cube n).Nonempty :=
    ((card_pos.mp ((cubePos n).trans_le (cardTB F n))).product (card_pos.mp (cubePos _))).product
      (card_pos.mp (cubePos _))
  simpa only [mass,expect_const ht,mul_one] using hiddenExp F n r (fun _ => 1)
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
private def introEnv (n k r u m c : ℕ) :
    (Bool × (Seed64 n k r u × Vec m) × Vec c × Vec k) ≃ Env (Sample n r) (Aux u m c) k where
  toFun := fun ⟨b,⟨s,z⟩,w,v⟩ => ((fun j => (s.X j,s.I j,s.R j,s.Y j)),v,b,s.U,z,w)
  invFun := fun ⟨x,v,b,U,z,w⟩ => (b,(⟨fun j => (x j).1,fun j => (x j).2.1,
    fun j => (x j).2.2.1,U,fun j => (x j).2.2.2⟩,z),w,v)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

private theorem encodedLen (F : FunEns) (h hp : HashFamily) (n k : ℕ)
    (o : Out64 n k) : (encodeOut64 F h hp n k o).length = outLen64 F h hp n k := by
  have hl {d : ℕ} (g : Fin k → Bits) (hg : ∀ i, (g i).length = d) :
      ((List.finRange k).flatMap g).length = k*d := join_len _ hg
  unfold encodeOut64 outLen64
  simp only [List.length_append,padLenB]
  rw [hl _ (d := F.ℓ n + h.outLen n + n + h.keyLen n)
    (fun i => by simp only [List.length_append,padLenB,index_len]),
    hl _ (d := n) (fun i => List.length_ofFn)]

private def runBit (A : Adv) (n m : ℕ) (y : Bits) (c : Vec (A.coins n)) : Bool :=
  A.run (encAdvice n m (y ++ List.ofFn c)) == [true]

private theorem runExp (A : Adv) (n : ℕ) (a : ℕ → ℕ) (y : Bits) :
    (𝔼 c, val (runBit A n (a n) y c)) = acceptProb A n a y := by
  let f (w : Bits) := val (A.run (encAdvice n (a n) (y ++ w)) == [true])
  have he (v : Bits) : val (v == [true]) = if v = [true] then (1:ℝ) else 0 := by
    by_cases h : v = [true] <;> simp [val,h]
  refine (cubeExp (A.coins n) f).symm.trans ?_
  rw [expect_eq_sum_div_card]
  simp [f,he,acceptProb,uniformProb]

private def pairOut (F : FunEns) (h hp : HashFamily) (n k m : ℕ)
    (s : Seed64 n k (h.keyLen n) (hp.keyLen n)) (z : Vec m) (b : Bool) :=
  encodeOut64 F h hp n k (if b then outD64 F h hp n k s else outE64 F h hp n k m s z)

private theorem playZero (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ)
    (s : Seed64 n k (h.keyLen n) (hp.keyLen n)) (z : Vec m) (b flip : Bool)
    (c : Vec (A.coins n)) (v : Vec k) (q : Hist (Sample n (h.keyLen n)) k) :
    play (world F h hp A n k m flip) 0 q
       (introEnv _ _ _ _ _ _ (b,(s,z),c,v)) =
      ((runBit A n m (pairOut F h hp n k m s z b) c == b) ^^ flip) := by
  let pre (j : Fin k) :=
    padTo (F.f 0 n (List.ofFn (s.X j))) (F.ℓ n) ++
      padTo ((h.eval n (List.ofFn (s.R j)) (List.ofFn (s.X j))).take
        ((s.I j).val + Nat.clog 2 (2*n))) (h.outLen n) ++
      indexBits (s.I j) ++ List.ofFn (s.R j)
  let bit (j : Fin k) := ip (List.ofFn (s.X j)) (List.ofFn (s.Y j))
  let row (j : Fin k) := pre j ++ bit j :: List.ofFn (s.Y j)
  let d := preLen F h n
  have hl (j) : (pre j).length = d := by
    simp only [pre,d,preLen,List.length_append,padLenB,index_len,List.length_ofFn]
  have ht (j) : (row j).take d = pre j := List.take_left' (hl j)
  have hb (j) : (row j).getD d false = bit j := by
    unfold row; rw [List.getD_append_right _ _ _ _ (hl j).le,hl,Nat.sub_self]
    rfl
  have hd (j) : (row j).drop (d+1) = List.ofFn (s.Y j) := by
    unfold row; rw [← List.drop_drop,List.drop_left' (hl j)]
    rfl
  have he : rows (world F h hp A n k m flip) 0 q
      (introEnv _ _ _ _ _ _ (b,(s,z),c,v)) = row := by
    funext j; rw [rows,if_neg (Nat.not_lt_zero _ )]; rfl
  rw [play,he]
  simp only [world,show preLen F h n = d from rfl,ht,hb,hd]
  have he2 : pairOut F h hp n k m s z b = if b then encodeOut64 F h hp n k (outD64 F h hp n k s) else encodeOut64 F h hp n k (outE64 F h hp n k m s z) := by cases b <;> rfl
  rw [he2]
  cases b
  all_goals simp only [introEnv,Equiv.coe_fn_mk,runBit,outD64,outE64,
    encodeOut64,fPrime64,Bool.false_eq_true,if_false,if_true,padExactB] <;> rfl

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
private theorem flipGap {T : Type} [Fintype T] [Nonempty T] (f : Bool → T → Bool) :
    ∃ flip : Bool, |(𝔼 t, val (f true t)) - (𝔼 t, val (f false t))| =
      2 * (𝔼 b, 𝔼 t, val ((f b t == b) ^^ flip)) - 1 := by
  have he (g : Bool → ℝ) : (𝔼 b, g b) = (g true + g false) / 2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  have ht (x : Bool) : val ((x == true) ^^ true) = 1 - val x := by cases x <;> norm_num [val]
  have hf (x : Bool) : val ((x == false) ^^ false) = 1 - val x := by cases x <;> norm_num [val]
  have hg (x : Bool) : val ((x == true) ^^ false) = val x := by cases x <;> rfl
  have hh (x : Bool) : val ((x == false) ^^ true) = val x := by cases x <;> rfl
  rcases le_total (𝔼 t, val (f false t)) (𝔼 t, val (f true t)) with h | h
  · refine ⟨false,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h),he]
    simp only [hg,hf,expect_sub_distrib,Fintype.expect_const]
    ring
  · refine ⟨true,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h),he]
    simp only [ht,hh,expect_sub_distrib,Fintype.expect_const]
    ring

theorem startGap (F : FunEns) (h hp : HashFamily) (A : Adv) (n : ℕ) [NeZero n]
    (k : ℕ → ℕ) (init : Sample n (h.keyLen n)) (t r : ℕ) [NeZero t] [NeZero r] (u : ℕ) :
    ∃ flip : Bool, advantage A n (m64 F k) (outLen64 F h hp n (k n))
      (binaryLawD64 F h hp n (k n)) (binaryLawE64 F h hp n (k n) (m64 F k n)) =
      2 * drift t r (world F h hp A n (k n) (m64 F k n) flip) u init 0 - 1 := by
  let m := m64 F k n
  let S := Seed64 n (k n) (h.keyLen n) (hp.keyLen n)
  let _ : Nonempty (Seed64 n (k n) (h.keyLen n) (hp.keyLen n)) :=
    ⟨⟨fun _ _ => false,fun _ => 0,fun _ _ => false,fun _ => false,fun _ _ => false⟩⟩
  let f (b : Bool) (x : (S × Vec m) × Vec (A.coins n) × Vec (k n)) :=
    runBit A n m (pairOut F h hp n (k n) m x.1.1 x.1.2 b) x.2.1
  obtain ⟨flip,hf⟩ := flipGap f
  refine ⟨flip,Eq.trans ?_ (hf.trans ?_)⟩
  · unfold advantage binaryLawD64 binaryLawE64
    simp only [sub_mul,sum_sub_distrib]
    rw [lawExp _ _ (fun _ _ => encodedLen _ _ _ _ _ _),
      lawExp _ _ (fun _ _ => encodedLen _ _ _ _ _ _)]
    have hq (b : Bool) : (𝔼 x, val (f b x)) =
        𝔼 s : S, 𝔼 z : Vec m, acceptProb A n (m64 F k) (pairOut F h hp n (k n) m s z b) := by
      simp only [f,prodExp,Fintype.expect_const]
      apply expect_congr rfl
      intro s _
      apply expect_congr rfl
      intro z _
      exact runExp A n (m64 F k) (pairOut F h hp n (k n) m s z b)
    rw [hq,hq]
    have ht (s : S) (z : Vec m) : pairOut F h hp n (k n) m s z true =
        encodeOut64 F h hp n (k n) (outD64 F h hp n (k n) s) := rfl
    rw [prodExp]
    simp only [ht,Fintype.expect_const]
    rfl
  · simp only [drift,path,Fintype.expect_const,pot]
    congr 2
    refine Eq.trans (prodExp (fun p => val ((f p.1 p.2 == p.1) ^^ flip))).symm ?_
    apply Fintype.expect_equiv (introEnv n (k n) (h.keyLen n) (hp.keyLen n) m (A.coins n))
    rintro ⟨b,⟨s,z⟩,c,v⟩
    rw [playZero]
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
private def midRow (F : FunEns) (h : HashFamily) (n : ℕ) (z : Item n (h.keyLen n))
    (b : Bool) := padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
    padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n))) (h.outLen n) ++
    indexBits z.1.1.2 ++ z.1.2 ++ b :: z.2

private theorem midRow_len (F : FunEns) (h : HashFamily) (n : ℕ)
    (z : Item n (h.keyLen n)) (hz : z ∈ (T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) (b : Bool) :
    (midRow F h n z b).length = rowLen F h n := by
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hr := (mem_cube_length _ _).mp (mem_product.mp hx).2
  have hl := (mem_cube_length _ _).mp hy
  simp only [midRow,List.length_append,padLenB,index_len,hr,List.length_cons,hl,rowLen,preLen]
  omega

private theorem gp {X V : Type} [Fintype X] [Fintype V] [Nonempty X] [Nonempty V]
    {k : ℕ} (G : Game X V k) (S : X → Prop) (j : Fin k)
    (t r : ℕ) [NeZero t] [NeZero r] (u : ℕ) (init : X)
    (g : Bits → ℝ) (hg : ∀ y, g y =
      𝔼 z : Fin k → Tape X V k t r, 𝔼 w, val (probe G j (path G u init z j.val) y w)) :
    avgGap t r G S u init j =
      𝔼 x, if S x then g (G.row x (G.bit x)) - (𝔼 b, g (G.row x b)) else 0 := by
  unfold avgGap gap
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  by_cases hx : S x
  · simp only [hx,if_true,expect_sub_distrib,quality_probe,Bool.false_eq_true,if_false,
      if_true,Fintype.expect_const,hg]
    rw [expect_comm (ι := Fin k → Tape X V k t r) (κ := Bool)]
  · simp [hx]

private theorem mul_gap (a p x : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (hp : 1/2 ≤ p) :
    a*x ≤ 2*|p*x| := by
  have h := le_abs_self (p*x)
  rcases le_total x 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos ha hn).trans (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_right hb hn,mul_le_mul_of_nonneg_right hp hn]

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
theorem probeGap (F : FunEns) (h hp : HashFamily) (A : Adv) (n k m : ℕ) [NeZero n]
    (flip : Bool) (init : Sample n (h.keyLen n))
    (t r : ℕ) [NeZero t] [NeZero r] (u : ℕ) (j : Fin k)
    (B : Adv) (a : ℕ → ℕ) (p : ℝ) (hp0 : 1/2 ≤ p)
    (hB : ∀ y ∈ cube (rowLen F h n), acceptProb B n a y =
      p * (𝔼 z : Fin k → Tape (Sample n (h.keyLen n)) (Aux (hp.keyLen n) m (A.coins n)) k t r,
      𝔼 w, val (probe (world F h hp A n k m flip) j
        (path (world F h hp A n k m flip) u init z j.val) y w))) :
    avgGap t r (world F h hp A n k m flip) (hidden F n (h.keyLen n)) u init j ≤
      2 * advantage B n a (rowLen F h n)
        ((fun n => lawOn ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n)
        (fun z => padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.2 ++ z.1.2 ++ ip z.1.1.1 z.2 :: z.2)) n)
        ((fun n => lawOn (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) ×ˢ
          (Finset.univ : Finset Bool))
        (fun z => padTo (F.f 0 n z.1.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.1.2 z.1.1.1.1).take (z.1.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.1.2 ++ z.1.1.2 ++ z.2 :: z.1.2)) n) := by
  let G := world F h hp A n k m flip
  let g (y : Bits) :=
    𝔼 z : Fin k → Tape (Sample n (h.keyLen n)) (Aux (hp.keyLen n) m (A.coins n)) k t r,
      𝔼 w, val (probe G j (path G u init z j.val) y w)
  let W := (T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n
  let R := midRow F h n
  let d (z : Item n (h.keyLen n)) := R z (ip z.1.1.1 z.2)
  let e (z : Item n (h.keyLen n) × Bool) := R z.1 z.2
  let f z := g (d z) - (𝔼 b, g (R z b))
  have h0 : 0 ≤ p64 F n ∧ p64 F n ≤ 1 := by
    rw [← mass_hidden F n (h.keyLen n)]
    exact mass_bounds _
  have h1 : avgGap t r G (hidden F n (h.keyLen n)) u init j =
      p64 F n * (𝔼 z ∈ W, f z) := by
    rw [gp _ _ _ _ _ _ _ g (fun _ => rfl)]
    exact hiddenExp F n (h.keyLen n) f
  rw [h1]
  refine le_trans (mul_gap _ _ _ h0.1 h0.2 hp0) ?_
  change 2 * |p * (𝔼 z ∈ W, f z)| ≤
    2 * advantage B n a (rowLen F h n) (lawOn W d) (lawOn (W ×ˢ univ) e)
  have hd (z) (hz : z ∈ W) : (d z).length = rowLen F h n := midRow_len _ _ _ z hz _
  have he (z) (hz : z ∈ W ×ˢ univ) : (e z).length = rowLen F h n :=
    midRow_len _ _ _ z.1 (mem_product.mp hz).1 _
  have he' {X : Type} (V : Finset X) (l : X → Bits)
      (hl : ∀ x ∈ V, (l x).length = rowLen F h n) :
      (𝔼 x ∈ V, acceptProb B n a (l x)) = p * (𝔼 x ∈ V, g (l x)) := by
    rw [mul_expect]
    exact expect_congr rfl (fun x hx => hB _ ((mem_cube_length _ _).mpr (hl x hx)))
  unfold advantage
  simp only [sub_mul,sum_sub_distrib]
  rw [lawExp _ _ hd, lawExp _ _ he, he' _ _ hd,he' _ _ he,expect_product (s := W)]
  simp only [f,expect_sub_distrib,mul_sub,e,le_refl]
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes Roll
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
def dataRoll (n a s : ℕ) [NeZero n] : Roll (Sample n a) :=
  (bool.vec n).prod ((fin n s).prod ((bool.vec a).prod (bool.vec n)))
def auxRoll (b m c : ℕ) : Roll (Aux b m c) :=
  bool.prod ((bool.vec b).prod ((bool.vec m).prod (bool.vec c)))
def envRoll (n a b m c k s : ℕ) [NeZero n] : Roll (Env (Sample n a) (Aux b m c) k) :=
  ((dataRoll n a s).vec k).prod ((bool.vec k).prod (auxRoll b m c))
def tapeRoll (n a b m c k t r s : ℕ) [NeZero n] [NeZero t] :
    Roll (Tape (Sample n a) (Aux b m c) k t r) :=
  (fin t s).prod (((dataRoll n a s).vec t).prod (((envRoll n a b m c k s).vec r).vec t))
def plan (n a b m c k t r s : ℕ) [NeZero n] [NeZero t] :=
  ((tapeRoll n a b m c k t r s).vec k).prod (envRoll n a b m c k s)
theorem plan_good (n a b m c k t r s : ℕ) [NeZero n] [NeZero t] :
    Good s (plan n a b m c k t r s) := by
  have l := goodBool s
  have x : Good s (dataRoll n a s) :=
    (l.vec n).prod ((goodFin n s).prod ((l.vec a).prod (l.vec n)))
  have y : Good s (auxRoll b m c) := l.prod ((l.vec b).prod ((l.vec m).prod (l.vec c)))
  have e : Good s (envRoll n a b m c k s) := (x.vec k).prod ((l.vec k).prod y)
  exact (((goodFin t s).prod ((x.vec t).prod ((e.vec r).vec t))).vec k).prod e

variable {α : Type} {i : α → Bits} {X Y : α → Type}
  {D : (a : α) → Roll (X a)} {A : (a : α) → Wire (X a)}
  {E : (a : α) → Roll (Y a)} {B : (a : α) → Wire (Y a)}
theorem both (ha : PT i D A) (hb : PT i E B)
    (w : (a : α) → ((D a).prod (E a)).U)
    (hw : R i (fun a => ((D a).prod (E a)).raw.code (w a))) :
    R i (fun a => (A a).code (((D a).prod (E a)).get (w a)).1) ∧
    R i (fun a => (B a).code (((D a).prod (E a)).get (w a)).2) ∧
    Test i (fun a => ((D a).prod (E a)).ok (w a) = true) := by
  change R i (fun a => (D a).raw.code (w a).1 ++ (E a).raw.code (w a).2) at hw
  obtain ⟨h1,h2⟩ := hw.split ha.length (fun a => (D a).raw.size _)
  exact ⟨(ha.run id (R.input i) (fun a => (w a).1) h1).1,
    (hb.run id (R.input i) (fun a => (w a).2) h2).1,
    ((ha.prod hb).run id (R.input i) w hw).2⟩
end
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes Roll
set_option maxHeartbeats 1800000
def depth (k t r : ℕ) := 2 * (k * (1 + (t * 1 + t * (r * (k * 1)))) + k * 1) + 1

lemma depth_cost (n a b m c k t r : ℕ) [NeZero n] [NeZero t] :
    2 * (plan n a b m c k t r (depth k t r)).cost + 1 = depth k t r := by
  simp [plan, tapeRoll, envRoll, dataRoll, auxRoll, Roll.prod, Roll.vec, Roll.fin, Roll.bool, depth]

def spanLen (n a b m c k t r s : ℕ) :=
  let x := n*1+(fw n s*1+(a*1+n*1))
  let y := 1+(b*1+(m*1+c*1))
  let e := k*x+(k*1+y)
  k*(fw t s*1+(t*x+t*(r*e))) + e
lemma spanLen_eq (n a b m c k t r s : ℕ) [NeZero n] [NeZero t] :
    (plan n a b m c k t r s).raw.len = spanLen n a b m c k t r s := rfl

def bundle (k m t r u j c : ℕ) (f : Bool) :=
  Nat.pair (Nat.pair (Nat.pair k m) (Nat.pair t r))
    (Nat.pair (Nat.pair u j) (Nat.pair c f.toNat))

lemma polyFw {m s : ℕ → ℕ} (h : IsPoly m) (g : IsPoly s) :
    IsPoly (fun n => fw (m n) (s n)) :=
  polyMul g (polyLe h (p:=fun n => Nat.clog 2 (m n)) (fun _ _ =>
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le))

variable {k m t r u j c a b : ℕ → ℕ}
lemma polyBundle (hk : IsPoly k) (hm : ∀ n, 1 ≤ n → m n ≤ k n)
    (ht : IsPoly t) (hr : IsPoly r) (hu : ∀ n, 1 ≤ n → u n ≤ t n) (hj : ∀ n, 1 ≤ n → j n < k n)
    (hc : IsPoly c) (f : ℕ → Bool) :
    IsPoly (fun n => bundle (k n) (m n) (t n) (r n) (u n) (j n) (c n) (f n)) :=
  polyPair (polyPair (polyPair hk (polyLe hk hm)) (polyPair ht hr))
    (polyPair (polyPair (polyLe ht hu) (polyLe hk (p:=j) (fun n hn => (hj n hn).le)))
      (polyPair hc (polyLe (polyConst 1) (p:=fun n => (f n).toNat)
        (fun n _ => by cases f n <;> decide))))

lemma polySpan (ha : IsPoly a) (hb : IsPoly b) (hm : IsPoly m) (hc : IsPoly c)
    (hk : IsPoly k) (ht : IsPoly t) (hr : IsPoly r) :
    IsPoly (fun n => spanLen n (a n) (b n) (m n) (c n) (k n) (t n) (r n) (depth (k n) (t n) (r n))) := by
  have hs : IsPoly (fun n => depth (k n) (t n) (r n)) := by
    unfold depth
    repeat' first | assumption | apply polyAdd | apply polyMul | apply polyConst
  unfold spanLen
  dsimp only
  repeat' first | assumption | exact polyId | apply polyAdd | apply polyFw | apply polyMul | apply polyConst
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes Roll
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000
noncomputable section

def pool (h hp : HashFamily) (A : Adv) (n k m t r : ℕ) [NeZero n] [NeZero t] :=
  plan n (h.keyLen n) (hp.keyLen n) m (A.coins n) k t r (depth k t r)

structure Trial (F : FunEns) (h hp : HashFamily) (A : Adv) where
  n : ℕ
  k : ℕ
  m : ℕ
  t : ℕ
  r : ℕ
  u : ℕ
  [npos : NeZero n]
  [tpos : NeZero t]
  j : Fin k
  flip : Bool
  ik : hp.inLen n = k
  om : hp.outLen n = m
  y : Bits
  yl : y.length = rowLen F h n
  w : (pool h hp A n k m t r).U

attribute [instance] Trial.npos Trial.tpos
variable {F : FunEns} {h hp : HashFamily} {A : Adv}
def packet (x : Trial F h hp A) :=
  enc x.n (enc (bundle x.k x.m x.t x.r x.u x.j.val (A.coins x.n) x.flip)
    (x.y ++ (pool h hp A x.n x.k x.m x.t x.r).raw.code x.w))

def reply (x : Trial F h hp A) :=
  let P := pool h hp A x.n x.k x.m x.t x.r
  let G := world F h hp A x.n x.k x.m x.flip
  if P.ok x.w then
    [probe G x.j (path G x.u (zeroSample x.n (h.keyLen x.n)) (P.get x.w).1 x.j.val)
      x.y (P.get x.w).2] else []

lemma readBundle {α : Type} {i : α → Bits} {k m t r u j c : α → ℕ} {f : α → Bool}
    (h0 : N i (fun a => bundle (k a) (m a) (t a) (r a) (u a) (j a) (c a) (f a))) :
    N i k ∧ N i m ∧ N i t ∧ N i r ∧ N i u ∧ N i j ∧ N i c ∧ R i (fun a => [f a]) := by
  unfold bundle at h0
  obtain ⟨l,q⟩ := h0.unpair
  obtain ⟨km,tr⟩ := l.unpair
  obtain ⟨uj,cf⟩ := q.unpair
  obtain ⟨hc,hf⟩ := cf.unpair
  refine ⟨km.unpair.1,km.unpair.2,tr.unpair.1,tr.unpair.2,uj.unpair.1,uj.unpair.2,hc,?_⟩
  exact (R.ite hf.eq_zero (R.const _ [false]) (R.const _ [true])).congr (by
    intro a; cases f a <;> simp)
lemma readDepth {α : Type} {i : α → Bits} {k t r : α → ℕ} (hk : N i k) (ht : N i t)
    (hr : N i r) : N i (fun a => depth (k a) (t a) (r a)) := by
  unfold depth
  repeat' first | assumption | apply N.add | apply N.mul | apply N.const
end
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes Roll
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
theorem machine (F : FunEns) (h hp : HashFamily) (A : Adv)
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hhp : hp.PTime) : R (packet (F:=F) (h:=h) (hp:=hp) (A:=A)) reply := by
  let i : Trial F h hp A → Bits := packet
  have hi : R i (fun x => enc x.n (enc (bundle x.k x.m x.t x.r x.u x.j.val (A.coins x.n) x.flip)
      (x.y ++ (pool h hp A x.n x.k x.m x.t x.r).raw.code x.w))) := R.input i
  have hn := hi.first
  obtain ⟨hk,hm,ht,hr,hu,hj,hc,hl⟩ := readBundle hi.rest.first
  have hs := readDepth hk ht hr
  have ho : N i (fun x => h.outLen x.n) :=
    (hn.add (((N.const i 2).mul hn).clog)).congr (fun x => (hout _ (NeZero.pos x.n)).symm)
  have ha := hn.keyLen hh ho
  have hb := hn.keyLen hhp (hm.congr (fun x => x.om.symm))
  have hd := (((((hn.param hF.2.1).add ho).add hn).add ha).add (N.const i 1)).add hn
  obtain ⟨hy,hw⟩ := hi.rest.rest.split hd (fun x => x.yl)
  have l := ptBool i
  have x := (l.vec hn).prod ((ptFin hn hs).prod ((l.vec ha).prod (l.vec hn)))
  have y := l.prod ((l.vec hb).prod ((l.vec hm).prod (l.vec hc)))
  have e := (x.vec hk).prod ((l.vec hk).prod y)
  have z := ((ptFin ht hs).prod ((x.vec ht).prod ((e.vec hr).vec ht))).vec hk
  obtain ⟨hz,he,hok⟩ := both z e (fun a => a.w) hw
  let out := fun a : Trial F h hp A => (pool h hp A a.n a.k a.m a.t a.r).get a.w
  refine (R.mask hok (worldPT F h hp A hf hF hh hin hout hhp
    (fun a => a.ik) (fun a => a.om) Trial.flip Trial.y Trial.j
    (fun a => (out a).1) (fun a => (out a).2) (fun a => NeZero.pos a.n)
    hn hk hm ht hr hu hc hl hy Trial.yl hj hz he)).congr ?_
  intro a
  unfold reply
  dsimp only
  split
  · rename_i H; exact (if_pos (show (pool h hp A a.n a.k a.m a.t a.r).ok a.w = true from H)).symm
  · rename_i H; exact (if_neg (show ¬ (pool h hp A a.n a.k a.m a.t a.r).ok a.w = true from H)).symm
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Realizes Roll Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

theorem cash {X : Type} [Fintype X] {s : ℕ} {P : Roll X} (hg : Good s P)
    (hs : 2 * P.cost + 1 = s) (B : Adv) (n : ℕ) (a : ℕ → ℕ)
    (hc : B.coins n = P.raw.len) :
    ∃ p : ℝ, 1/2 ≤ p ∧ ∀ (y : Bits) (f : X → Bool),
      (∀ w, B.run (encAdvice n (a n) (y ++ P.raw.code w)) =
        if P.ok w then [f (P.get w)] else []) →
      acceptProb B n a y = p * (𝔼 x, val (f x)) := by
  obtain ⟨inj,card,p,hp,hp',lo,he⟩ := hg
  refine ⟨p,?_,?_⟩
  · have ht : (2:ℝ)*P.cost < 2^s := by
      exact_mod_cast (show 2 * P.cost < 2^s from lt_trans (by omega : 2 * P.cost < s) Nat.lt_two_pow_self)
    have hz : (P.cost : ℝ) / 2^s ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  intro y f hr
  have hset : cube (B.coins n) = univ.image P.raw.code := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨w,_,rfl⟩ := mem_image.mp hb
      exact (mem_cube_length _ _).mpr ((P.raw.size w).trans hc.symm)
    · rw [card_image_of_injective _ inj, card_univ,card, hc]
      unfold cube Levin2003.cube
      rw [card_image_of_injective _ List.ofFn_injective,card_univ]
      simp
  let H := fun b => B.run (encAdvice n (a n) (y ++ b)) = [true]
  have ha : acceptProb B n a y = 𝔼 b ∈ cube (B.coins n), if H b then (1:ℝ) else 0 := by
    rw [expect_eq_sum_div_card,← sum_filter]
    simp [acceptProb,uniformProb,H]
  rw [ha,hset,expect_image inj.injOn,← he (fun x => val (f x))]
  apply expect_congr rfl
  intro w _
  unfold H
  rw [hr]
  cases P.ok w <;> cases f (P.get w) <;> simp [val]
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open scoped BigOperators
open Realizes Roll Finset
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
theorem realize (F : FunEns) (h hp : HashFamily) (A : Adv)
    (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0)) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hhp : hp.PTime)
    (k m t r u j : ℕ → ℕ) (flip : ℕ → Bool)
    (hk : IsPoly k) (hm : ∀ n, 1 ≤ n → m n ≤ k n)
    (ht : IsPoly t) (hr : IsPoly r) (hu : ∀ n, 1 ≤ n → u n ≤ t n) (hj : ∀ n, 1 ≤ n → j n < k n)
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m n) :
    ∃ a : ℕ → ℕ, IsPoly a ∧ ∃ B : Adv, ∀ n [NeZero n] [NeZero (t n)],
    ∃ p : ℝ, 1/2 ≤ p ∧ ∀ y ∈ cube (rowLen F h n), acceptProb B n a y =
      p * (𝔼 z : Fin (k n) → Tape (Sample n (h.keyLen n)) (Aux (hp.keyLen n) (m n) (A.coins n)) (k n) (t n) (r n),
      𝔼 w, val (probe (world F h hp A n (k n) (m n) (flip n)) ⟨j n,hj n (NeZero.pos n)⟩
        (path (world F h hp A n (k n) (m n) (flip n)) (u n) (zeroSample n (h.keyLen n)) z (j n)) y w)) := by
  obtain ⟨M,hM,hrun⟩ := machine F h hp A hf hF hh hin hout hhp
  let a := fun n => bundle (k n) (m n) (t n) (r n) (u n) (j n) (A.coins n) (flip n)
  let coins := fun n => spanLen n (h.keyLen n) (hp.keyLen n) (m n) (A.coins n)
    (k n) (t n) (r n) (depth (k n) (t n) (r n))
  let B : Adv := ⟨M,hM,coins,polySpan hh.1 hhp.1 (polyLe hk hm) A.coinsPoly hk ht hr⟩
  refine ⟨a,polyBundle hk hm ht hr hu hj A.coinsPoly flip,B,?_⟩
  intro n nn nt
  let P := pool h hp A n (k n) (m n) (t n) (r n)
  have hg : Good (depth (k n) (t n) (r n)) P := plan_good .. 
  obtain ⟨p,hp0,he⟩ := cash hg (depth_cost ..) B n a rfl
  refine ⟨p,hp0,?_⟩
  intro y hy
  let G := world F h hp A n (k n) (m n) (flip n)
  let J : Fin (k n) := ⟨j n,hj n (NeZero.pos n)⟩
  let x := zeroSample n (h.keyLen n)
  have hh0 := he y (fun v => probe G J (path G (u n) x v.1 (j n)) y v.2) (fun w =>
    hrun ⟨n,k n,m n,t n,r n,u n,J,flip n,hpin n (NeZero.pos n), hpout n (NeZero.pos n),
      y,(mem_cube_length _ _).mp hy,w⟩)
  rw [hh0,← univ_product_univ,expect_product]
end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem param_bounds (k n d : ℕ) :
    0 < param k n d ∧ k ≤ param k n d := by
  let x := 100*(k+1)*(n+1)^(d+1)
  have h : k+1 ≤ x :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < (n+1)^(d+1) by positivity))
  have hp : k+1 ≤ param k n d :=
    h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  omega

private theorem mass_bounds64 (F : FunEns) (n : ℕ) [NeZero n] :
    0 ≤ p64 F n ∧ p64 F n ≤ 1 := by
  rw [← mass_hidden F n 0]
  exact mass_bounds _

private theorem m64_bound (F : FunEns) (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    m64 F k n ≤ k n := by
  let _ : NeZero n := ⟨by omega⟩
  apply Nat.floor_le_of_le
  refine (sub_le_self _ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))).trans ?_
  exact mul_le_of_le_one_right (by positivity) (mass_bounds64 F n).2

private noncomputable def quotaB (F : FunEns) (n t : ℕ) := Nat.floor (p64 F n * t)

private theorem quota_bound (F : FunEns) (n t : ℕ) [NeZero n] [NeZero t] :
    quotaB F n t ≤ t ∧ |p64 F n - (quotaB F n t:ℝ)/t| ≤ 1 / (t:ℝ) := by
  obtain ⟨h0,h1⟩ := mass_bounds64 F n
  have ht : (0:ℝ) < t := by exact_mod_cast NeZero.pos t
  have hlo : (quotaB F n t:ℝ) ≤ p64 F n * t := Nat.floor_le (mul_nonneg h0 ht.le)
  have hhi : p64 F n * t < (quotaB F n t:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.floor_le_of_le (mul_le_of_le_one_left ht.le h1),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ ht).mpr hlo)), sub_le_iff_le_add,
    ← add_div, le_div_iff₀ ht]
  exact hhi.le.trans_eq (add_comm ..)

end HILL.PRG.Stage
namespace HILL.PRG.Stage
open Finset Realizes
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem choose_probe (F : FunEns) (h hp : HashFamily) (A : Adv)
    (k t r : ℕ → ℕ) [∀ n, NeZero (t n)] [∀ n, NeZero (r n)]
    (hhp : hp.IsUniversal) (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (hk : ∀ n, 1 ≤ n → 125 * n ^ 3 ≤ k n)
    (ht : ∀ n, k n ≤ t n)
    (n : ℕ) : ∃ z : Bool × ℕ, ∀ [NeZero n], ∃ hj : z.2 < k n,
      advantage A n (m64 F k) (outLen64 F h hp n (k n))
        (binaryLawD64 F h hp n (k n)) (binaryLawE64 F h hp n (k n) (m64 F k n)) ≤
      2 * (Real.exp (-(n:ℝ)) + 1/(2:ℝ)^n) +
      2 * (k n:ℝ) * (avgGap (t n) (r n) (world F h hp A n (k n) (m64 F k n) z.1)
        (hidden F n (h.keyLen n)) (quotaB F n (t n)) (zeroSample n (h.keyLen n)) ⟨z.2,hj⟩ +
        (2 * err (t n) (r n) + 1 / (t n:ℝ))) := by
  by_cases hn : 1 ≤ n
  · let _ : NeZero n := ⟨by omega⟩
    let x := zeroSample n (h.keyLen n)
    let u := quotaB F n (t n)
    have hk' : 0 < k n := lt_of_lt_of_le (by positivity) (hk n hn)
    obtain ⟨flip,hs⟩ := startGap F h hp A n k x (t n) (r n) u
    let G := world F h hp A n (k n) (m64 F k n) flip
    obtain ⟨hu,hq⟩ := quota_bound F n (t n)
    obtain ⟨j,hj⟩ := telescope (t:=t n) (r:=r n) G (hidden F n (h.keyLen n)) u hu
      (by rw [mass_hidden]; exact hq) x hk'
    have he := terminal (r:=r n) F h hp A n (k n) (m64 F k n) flip x hhp
      (hpin n hn) (hpout n hn) (hk n hn) (ht n) hu hq rfl (p64_lower F n)
    refine ⟨(flip,j.val),fun [_] => ⟨j.isLt,?_⟩⟩
    rw [hs]
    change 2 * drift (t n) (r n) G u x 0 - 1 ≤
      2 * (Real.exp (-(n:ℝ)) + 1/(2:ℝ)^n) +
      2 * (k n:ℝ) * (avgGap (t n) (r n) G (hidden F n (h.keyLen n)) u x j +
        (2 * err (t n) (r n) + 1 / (t n:ℝ)))
    change drift (t n) (r n) G u x (k n) ≤ _ at he
    linarith only [hj,he]
  · exact ⟨(false,0),fun [_] => absurd (NeZero.pos n) hn⟩
end HILL.PRG.Stage

open HILL.PRG HILL.PRG.Stage
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
theorem solution (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0))
    (hdeg : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ cube n,
      Dtilde (cube n) (F.f 0 n) (F.f 0 n x) ≤ n - 1)
    (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (hk : ∀ n, 1 ≤ n → 125 * n ^ 3 ≤ k n)
    (h hp : HashFamily) (hh : h.IsUniversal) (hhp : hp.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (A : Adv)
    (hA : ¬ Negligible (fun n => advantage A n (m64 F k) (outLen64 F h hp n (k n))
      (binaryLawD64 F h hp n (k n)) (binaryLawE64 F h hp n (k n) (m64 F k n)))) :
    ∃ a : ℕ → ℕ, IsPoly a ∧ ¬ CompIndist a (fun n => F.ℓ n + h.outLen n + n + h.keyLen n + 1 + n)
      (fun n => lawOn ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n)
        (fun z => padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.2 ++ z.1.2 ++ ip z.1.1.1 z.2 :: z.2))
      (fun n => lawOn (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) ×ˢ
          (Finset.univ : Finset Bool))
        (fun z => padTo (F.f 0 n z.1.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.1.2 z.1.1.1.1).take (z.1.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.1.2 ++ z.1.1.2 ++ z.2 :: z.1.2)) := by
  classical
  by_contra hn
  apply hA
  intro d
  let t (n : ℕ) := param (k n) n d
  let r (n : ℕ) := (t n)^3
  let u (n : ℕ) := quotaB F n (t n)
  let _ : ∀ n, NeZero (t n) := fun n => ⟨(param_bounds _ _ _).1.ne'⟩
  let _ : ∀ n, NeZero (r n) := fun n => ⟨pow_ne_zero 3 (NeZero.ne (t n))⟩
  have hpK := Stage.polyParam hkpt
  have ht : IsPoly t :=
    polyPow (polyMul (polyMul (polyConst 100) (polyAdd hpK (polyConst 1)))
      (polyPow (polyAdd polyId (polyConst 1)) (d+1))) 2
  have hu (n) (hpos : 1 ≤ n) : u n ≤ t n := by
    let _ : NeZero n := ⟨by omega⟩
    exact (quota_bound F n (t n)).1
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice (choose_probe F h hp A k t r hhp hpin hpout hk
    (fun n => (param_bounds (k n) n d).2))
  have hj (n) (hpos : 1 ≤ n) : (z n).2 < k n := by
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨h,_⟩ := hz n
    exact h
  obtain ⟨a,ha,B,hB⟩ := realize F h hp A hf hF hh.1 hin hout hhp.1 k (m64 F k) t r u
    (fun n => (z n).2) (fun n => (z n).1) hpK (m64_bound F k) ht (polyPow ht 3) hu hj hpin hpout
  have hν := (Classical.not_not.mp (fun hbad => hn ⟨a,ha,hbad⟩)) B
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (asym k hpK d _ hν)
  refine ⟨max N 1, fun n hpos => ?_⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨hj',hgap⟩ := hz n
  obtain ⟨p,hp0,hacc⟩ := hB n
  have hprobe := probeGap F h hp A n (k n) (m64 F k n) (z n).1 (zeroSample n (h.keyLen n))
    (t n) (r n) (u n) ⟨(z n).2,hj'⟩ B a p hp0 hacc
  refine lt_of_le_of_lt (hgap.trans ?_) (hN n (by omega))
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hprobe le_rfl) (by positivity))
