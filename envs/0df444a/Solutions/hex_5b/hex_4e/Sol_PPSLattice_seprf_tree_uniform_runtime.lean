-- Prove2me | solution 1 for PPSLattice.seprf_tree_uniform_runtime
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:20:32.674439+00:00
-- url     : https://prove2.me/submissions/a5656bc1-aafc-451e-8d41-495b9a257f21

import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

set_option autoImplicit false
set_option maxHeartbeats 1500000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] theorem poly_nat_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  refine ⟨((PolyProgram.natAsList.product (PolyProgram.identity Nat.bits)).comp
    (PolyProgram.listGetD encodeBool false)).congr _ ?_⟩
  intro x
  change (x.1.bits[x.2]?).getD false = x.1.testBit x.2
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

end PPSLattice

namespace PPSLattice

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

end PPSLattice

namespace PPSLattice.TwoKeyTree

@[simp] theorem nodeWord_length {n : ℕ} (p : Node n) :
    (nodeWord p).length = n+1 := by simp [nodeWord]

end PPSLattice.TwoKeyTree

namespace PPSLattice
namespace TwoKeyTree

abbrev RawNode := Str × Bool
abbrev RawMask := List RawNode
abbrev RawExpansion := Str → RawNode × RawNode

def rawXor (x y : Str) : Str := (x.zip y).map (fun p => xor p.1 p.2)

@[fun_prop] theorem poly_rawXor : Poly (fun x : Str × Str => rawXor x.1 x.2) := by
  unfold rawXor
  refine Poly.list_map (f := fun (_ : Str × Str) (p : Bool × Bool) => xor p.1 p.2) ?_
    Poly.list_zip
  exact Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) ⟨PolyProgram.boolXor⟩ Poly.snd

@[fun_prop] private theorem poly_bool_nat : Poly (Bool.toNat) := by
  refine ⟨PolyProgram.boolFunction encodeBool Nat.bits Bool.toNat ?_⟩
  intro a b h
  simpa [encodeBool] using h

def rawMaskGet (m : RawMask) (x t : Bool) : RawNode :=
  m.getD (2*x.toNat+t.toNat) ([],false)

@[fun_prop] private theorem poly_rawMaskGet : Poly (fun x : RawMask × Bool × Bool =>
    rawMaskGet x.1 x.2.1 x.2.2) := by
  unfold rawMaskGet
  fun_prop

/-- One evaluator transition on native binary data. The slice bounds the next seed by the
length of its predecessor, even if the expand program receives malformed data. -/
def rawStep (g : RawExpansion) (s : RawNode) (m : RawMask) (b : Bool) : RawNode :=
  let kids := g s.1
  let p := if b then kids.2 else kids.1
  let corr := rawMaskGet m b s.2
  (rawXor (p.1.take s.1.length) corr.1, xor p.2 corr.2)

@[fun_prop] private theorem poly_rawStep (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawNode × RawMask × Bool => rawStep g x.1 x.2.1 x.2.2) := by
  unfold rawStep
  dsimp only
  have hk : Poly (fun x : RawNode × RawMask × Bool => g x.1.1) := Poly.comp hg (by fun_prop)
  have hp : Poly (fun x : RawNode × RawMask × Bool => if x.2.2 then (g x.1.1).2 else (g x.1.1).1) :=
    Poly.ite (by fun_prop) (Poly.comp Poly.snd hk) (Poly.comp Poly.fst hk)
  have hm : Poly (fun x : RawNode × RawMask × Bool => rawMaskGet x.2.1 x.2.2 x.1.2) := by fun_prop
  have hx : Poly (fun x : Bool × Bool => xor x.1 x.2) := ⟨PolyProgram.boolXor⟩
  have hs : Poly (fun x : RawNode × RawMask × Bool => x.1.1.length) := by fun_prop
  refine Poly.pair ?_ ?_
  · exact Poly.comp (f := fun p : Str × Str => rawXor p.1 p.2) poly_rawXor (Poly.pair
      (Poly.comp poly_take (Poly.pair (Poly.comp Poly.fst hp) hs)) (Poly.comp Poly.fst hm))
  · exact Poly.comp (f := fun p : Bool × Bool => xor p.1 p.2) hx
      (Poly.pair (Poly.comp Poly.snd hp) (Poly.comp Poly.snd hm))

private theorem rawStep_length (g : RawExpansion) (s : RawNode) (m : RawMask) (b : Bool) :
    (rawStep g s m b).1.length ≤ s.1.length := by
  simp [rawStep, rawXor]

/-- Run the finite-depth tree through a fold with a length-preserving state. -/
def rawFollow (g : RawExpansion) (s : RawNode) (ms : List RawMask) (w : Str) : RawNode :=
  (ms.zip w).foldl (fun p q => rawStep g p q.1 q.2) s

private theorem rawNode_encoding_length (s : RawNode) :
    (enc s).length = 6*s.1.length+2 := by
  cases s with
  | mk seed t =>
    change (encodePair (encodeList encodeBool) encodeBool (seed,t)).length = _
    rw [encodePair_length, BooleanLists.length]
    simp [encodeBool]
    omega

/-- The native tree evaluator has a uniform polynomial-time witness from its single-step
expansion program. The fold state never grows. -/
@[fun_prop] theorem poly_rawFollow (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawNode × List RawMask × Str => rawFollow g x.1 x.2.1 x.2.2) := by
  let codeStep : PolyProgram (encodePair enc enc) enc
      (fun x : RawNode × (RawMask × Bool) => rawStep g x.1 x.2.1 x.2.2) := (poly_rawStep g hg).program
  have hStep : ∀ (s : RawNode) (p : RawMask × Bool),
      (enc (rawStep g s p.1 p.2)).length ≤ (enc s).length + 0*(2*(enc p).length+1) := by
    intro s p
    rw [rawNode_encoding_length, rawNode_encoding_length]
    have h := rawStep_length g s p.1 p.2
    omega
  let F := codeStep.listFoldLinear (([],false) : RawMask × Bool) 0 hStep
  have hf : Poly (fun x : List (RawMask × Bool) × RawNode =>
      x.1.foldl (fun p q => rawStep g p q.1 q.2) x.2) := ⟨F⟩
  unfold rawFollow
  have hz : Poly (fun x : RawNode × List RawMask × Str => x.2.1.zip x.2.2) :=
    Poly.comp Poly.list_zip Poly.snd
  exact Poly.comp hf (Poly.pair hz Poly.fst)

end TwoKeyTree
end PPSLattice

namespace PPSLattice
namespace TwoKeyTree

def toRaw {n : ℕ} (p : Node n) : RawNode := (List.ofFn p.1, p.2)

def toRawMask {n : ℕ} (m : Mask n) : RawMask :=
  [toRaw (m false false), toRaw (m false true), toRaw (m true false), toRaw (m true true)]

@[simp] private theorem rawMaskGet_toRawMask {n : ℕ} (m : Mask n) (b t : Bool) :
    rawMaskGet (toRawMask m) b t = toRaw (m b t) := by
  cases b <;> cases t <;> rfl

private theorem rawXor_ofFn {n : ℕ} (a b : Seed n) :
    rawXor (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => xor (a i) (b i)) := by
  unfold rawXor
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

@[simp] theorem toRaw_xorNode {n : ℕ} (a b : Node n) :
    toRaw (xorNode a b) = (rawXor (toRaw a).1 (toRaw b).1, xor (toRaw a).2 (toRaw b).2) := by
  simp [toRaw, xorNode, rawXor_ofFn]

def nativeExpand (expand : Str → Str) (w : Str) : RawNode × RawNode :=
  let code := expand w
  let n := w.length
  ((code.take n, code.getD n false), ((code.drop (n+1)).take n, code.getD (2*n+1) false))

@[fun_prop] theorem poly_nativeExpand (expand : Str → Str) (h : Poly expand) : Poly (nativeExpand expand) := by
  unfold nativeExpand
  dsimp only
  have hLen : Poly (List.length : Str → ℕ) := Poly.list_length
  have h1 : Poly (fun _ : Str => 1) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have h2 : Poly (fun _ : Str => 2) := OAI.MetricKMedian.Binary.Automatic.Poly.const 2
  have hAdd : Poly (fun w : Str => w.length+1) := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add (Poly.pair hLen h1)
  have hMul : Poly (fun w : Str => 2*w.length+1) := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
    (Poly.pair (Poly.comp Poly.nat_mul (Poly.pair h2 hLen)) h1)
  exact Poly.pair (Poly.pair (Poly.comp poly_take (Poly.pair h hLen))
    (Poly.comp (poly_getD false) (Poly.pair h hLen)))
    (Poly.pair (Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair h hAdd)) hLen))
      (Poly.comp (poly_getD false) (Poly.pair h hMul)))

private theorem decode_two_nodes {n : ℕ} (p q : Node n) :
    let code := nodeWord p ++ nodeWord q
    ((code.take n, code.getD n false), ((code.drop (n+1)).take n, code.getD (2*n+1) false)) =
      (toRaw p, toRaw q) := by
  dsimp only
  have htake (r : Node n) (xs : Str) : (nodeWord r ++ xs).take n = List.ofFn r.1 := by
    unfold nodeWord
    rw [List.append_assoc, List.take_left' List.length_ofFn]
  have hget (r : Node n) (xs : Str) : (nodeWord r ++ xs).getD n false = r.2 := by
    unfold nodeWord
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl
  rw [htake, hget, List.drop_left' (nodeWord_length p)]
  have hsum : 2*n+1 = (n+1)+n := by omega
  rw [hsum, List.getD_append_right _ _ _ _ (by simp), nodeWord_length, Nat.add_sub_cancel_left]
  rw [← List.append_nil (nodeWord q), htake, hget]
  rfl

private theorem nativeExpand_atLength (g : ExpansionFamily) (w : Str) (n : ℕ) (h : w.length = n) :
    nativeExpand (expansionWord g) w =
      (toRaw (g n (fun i => w.getD i.val false) false),
        toRaw (g n (fun i => w.getD i.val false) true)) := by
  subst n
  exact decode_two_nodes _ _

theorem nativeExpand_roundtrip (g : ExpansionFamily) {n : ℕ} (s : Seed n) :
    nativeExpand (expansionWord g) (List.ofFn s) = (toRaw (g n s false), toRaw (g n s true)) := by
  rw [nativeExpand_atLength g (List.ofFn s) n List.length_ofFn]
  have hs : (fun i : Fin n => (List.ofFn s).getD i.val false) = s := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hs]

private theorem rawStep_roundtrip (g : ExpansionFamily) {n : ℕ} (p : Node n) (m : Mask n) (b : Bool) :
    rawStep (nativeExpand (expansionWord g)) (toRaw p) (toRawMask m) b = toRaw (step (g n) p m b) := by
  have hr := nativeExpand_roundtrip g p.1
  unfold rawStep step
  dsimp only
  simp only [show (toRaw p).1 = List.ofFn p.1 from rfl, hr, rawMaskGet_toRawMask, toRaw_xorNode]
  cases b <;> simp [toRaw, List.take_of_length_le]

/-- The bounded native loop exactly realizes the mathematical evaluator for all path/mask lengths. -/
theorem rawFollow_roundtrip (g : ExpansionFamily) {n : ℕ} (p : Node n) (ms : List (Mask n)) (x : Str) :
    rawFollow (nativeExpand (expansionWord g)) (toRaw p) (ms.map toRawMask) x = toRaw (follow (g n) p ms x) := by
  induction ms generalizing p x with
  | nil => rfl
  | cons m ms ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      change rawFollow _ (rawStep _ (toRaw p) (toRawMask m) b) (ms.map toRawMask) x = _
      rw [rawStep_roundtrip]
      exact ih _ _

private def rawParseNode (clock bits : Str) : RawNode :=
  ((boundedRange clock clock.length).map (fun j => bits.getD j false), bits.getD clock.length false)

@[fun_prop] private theorem poly_rawParseNode : Poly (fun p : Str × Str => rawParseNode p.1 p.2) := by
  unfold rawParseNode
  have hr : Poly (fun p : Str × Str => boundedRange p.1 p.1.length) :=
    Poly.comp poly_boundedRange (Poly.pair Poly.fst (Poly.comp Poly.list_length Poly.fst))
  have hs : Poly (fun x : (Str × Str) × ℕ => x.1.2.getD x.2 false) :=
    Poly.comp (poly_getD false) (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)
  exact Poly.pair (Poly.list_map (f := fun (p : Str × Str) j => p.2.getD j false) hs hr)
    (Poly.comp (poly_getD false) (Poly.pair Poly.snd (Poly.comp Poly.list_length Poly.fst)))

private theorem rawParseNode_eq (w bits : Str) : rawParseNode w bits = toRaw (parseNode w.length bits) := by
  unfold rawParseNode toRaw parseNode
  rw [boundedRange_of_le _ _ le_rfl]
  congr 1
  apply List.ext_getElem <;> simp

private def rawParseLayer (x word : Str) : RawMask :=
  let fs := BeyondDS.untup word
  [rawParseNode x (fs.getD 0 []), rawParseNode x (fs.getD 1 []),
    rawParseNode x (fs.getD 2 []), rawParseNode x (fs.getD 3 [])]

@[fun_prop] private theorem poly_rawParseLayer : Poly (fun p : Str × Str => rawParseLayer p.1 p.2) := by
  unfold rawParseLayer
  dsimp only
  fun_prop

private theorem rawParseLayer_eq (w word : Str) :
    rawParseLayer w word = toRawMask (parseLayer w.length word) := by
  simp [rawParseLayer, rawParseNode_eq, toRawMask, parseLayer]

private def nativeEvalCarrier (expand : Str → Str) (key input : Str) : Bool :=
  let fs := BeyondDS.untup key
  (rawFollow (nativeExpand expand) (rawParseNode input (fs.getD 0 []))
    (fs.tail.map (rawParseLayer input)) input).2

theorem nativeEvalCarrier_correct (g : ExpansionFamily) (key input : Str) :
    nativeEvalCarrier (expansionWord g) key input = evalCarrier g key input := by
  unfold nativeEvalCarrier evalCarrier readCarrier
  dsimp only
  have hm : rawParseLayer input = toRawMask ∘ parseLayer input.length := funext (rawParseLayer_eq input)
  rw [rawParseNode_eq, hm, ← List.map_map, rawFollow_roundtrip]
  rfl

/-- Exact polynomial-time tree evaluation on key and input strings with native expansion. -/
theorem poly_evalCarrier (g : ExpansionFamily) (h : Poly (expansionWord g)) :
    Poly (fun x : Str × Str => evalCarrier g x.1 x.2) := by
  have he : (fun x : Str × Str => evalCarrier g x.1 x.2) = fun x =>
      nativeEvalCarrier (expansionWord g) x.1 x.2 := funext fun x =>
    (nativeEvalCarrier_correct g x.1 x.2).symm
  rw [he]
  unfold nativeEvalCarrier
  dsimp only
  let f := fun p : Str × Str => (BeyondDS.untup p.1).tail
  have hf : Poly f := Poly.comp Poly.list_tail (Poly.comp poly_untup Poly.fst)
  have hm : Poly (fun x : Str × Str => (f x).map (rawParseLayer x.2)) :=
    Poly.list_map (f := fun (p : Str × Str) y => rawParseLayer p.2 y)
      (Poly.comp poly_rawParseLayer (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)) hf
  have hn : Poly (fun x : Str × Str => rawParseNode x.2 ((BeyondDS.untup x.1).getD 0 [])) := by
    fun_prop
  exact Poly.comp Poly.snd (Poly.comp (poly_rawFollow _ (poly_nativeExpand _ h))
    (Poly.pair hn (Poly.pair hm Poly.snd)))

end TwoKeyTree
end PPSLattice

namespace PPSLattice
namespace TwoKeyBundle

@[fun_prop] private theorem poly_pairDecode : Poly pairDecode := by
  unfold pairDecode
  fun_prop

@[fun_prop] private theorem poly_getPairs : Poly getPairs := by
  unfold getPairs
  refine Poly.list_map (f := fun (_ : List Str) w => pairDecode w) (Poly.comp poly_pairDecode Poly.snd) ?_
  fun_prop

private def equivTag (fs : List Str) : Bool :=
  let first := fs.getD 0 []
  (decide (first.length = 1)) && first.getD 0 false

private theorem equivTag_true (fs : List Str) : equivTag fs = true ↔ fs.getD 0 [] = [true] := by
  unfold equivTag
  dsimp only
  cases fs.getD 0 [] with
  | nil => decide
  | cons b bs => cases bs <;> simp

@[fun_prop] private theorem poly_equivTag : Poly equivTag := by
  unfold equivTag
  dsimp only
  fun_prop

@[fun_prop] private theorem poly_keys : Poly keys := by
  unfold keys
  dsimp only
  have he : (fun w : Str => if (BeyondDS.untup w).getD 0 [] = [true] then
      (getPairs (BeyondDS.untup w)).map Prod.fst else (BeyondDS.untup w).tail) =
    (fun w : Str => if equivTag (BeyondDS.untup w) then (getPairs (BeyondDS.untup w)).map Prod.fst
      else (BeyondDS.untup w).tail) := by
    funext w
    by_cases h : (BeyondDS.untup w).getD 0 [] = [true]
    · simp only [if_pos h, if_pos ((equivTag_true _).mpr h)]
    · simp only [if_neg h, if_neg (fun ht => h ((equivTag_true _).mp ht))]
  rw [he]
  refine Poly.ite (Poly.comp poly_equivTag poly_untup) ?_ (Poly.comp Poly.list_tail poly_untup)
  exact Poly.list_map (f := fun (_ : Str) (p : Str × Str) => p.1) (Poly.comp Poly.fst Poly.snd)
    (Poly.comp poly_getPairs poly_untup)

@[fun_prop] private theorem poly_normalKey : Poly normalKey := by
  unfold normalKey
  fun_prop

@[fun_prop] private theorem poly_bool_eq : Poly (fun p : Bool × Bool => decide (p.1=p.2)) :=
  ⟨PolyProgram.boolEq⟩

private theorem poly_chosenFields (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × (Str × Str) × Bool => chooseKey T x.1 x.2.1 x.2.2) := by
  unfold chooseKey
  apply Poly.ite_prop (p := fun x : Str × (Str × Str) × Bool => T.eval x.2.1.1 x.1 = x.2.2)
  · have hp : Poly (fun x : Str × (Str × Str) × Bool => T.eval x.2.1.1 x.1) := by
      exact Poly.comp (g := fun x : Str × (Str × Str) × Bool => (x.2.1.1,x.1)) hT (by fun_prop)
    exact Poly.comp poly_bool_eq (Poly.pair hp (Poly.comp Poly.snd Poly.snd))
  · fun_prop
  · fun_prop

/-- The deterministic evaluator of the independent-coordinate bundle runs in polynomial time. -/
theorem poly_bundle_eval (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × Str => (scheme T).eval x.1 x.2) := by
  change Poly (fun x : Str × Str => (keys x.1).map (fun k => T.eval k x.2))
  exact Poly.list_map (f := fun (x : Str × Str) k => T.eval k x.2)
    (Poly.comp hT (Poly.pair Poly.snd (Poly.comp Poly.snd Poly.fst)))
    (Poly.comp poly_keys Poly.fst)

/-- The deterministic Sim2 map runs in polynomial time under the same hypothesis. -/
theorem poly_bundle_equivocate (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × Str => equivocate T x.1 x.2) := by
  let inputs := fun x : Str × Str => (getPairs (BeyondDS.untup x.1)).zip x.2
  let choice := fun (x : Str × Str) (p : (Str × Str) × Bool) =>
    chooseKey T ((BeyondDS.untup x.1).getD 1 []) p.1 p.2
  have he : (fun x : Str × Str => normalKey ((inputs x).map (choice x))) =
      (fun x => equivocate T x.1 x.2) := by
    funext x
    simp only [inputs, choice, List.map_zip_eq_zipWith, equivocate]
    rfl
  rw [← he]
  have hMany : Poly inputs :=
    Poly.comp Poly.list_zip (Poly.pair (Poly.comp poly_getPairs (Poly.comp poly_untup Poly.fst)) Poly.snd)
  have hChoose := poly_chosenFields T hT
  have hp : Poly (fun x : (Str × Str) × ((Str × Str) × Bool) => choice x.1 x.2) := by
    have ht : Poly (fun x : (Str × Str) × ((Str × Str) × Bool) => ((BeyondDS.untup x.1.1).getD 1 [])) := by
      fun_prop
    exact Poly.comp hChoose (Poly.pair ht Poly.snd)
  exact Poly.comp poly_normalKey (Poly.list_map hp hMany)

end TwoKeyBundle
namespace NativeTupleMachines

def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

theorem polyTimeOn_tup_two_of_native (f : Str × Str → Str) (h : Poly f) :
    PolyTimeOn (fun x : Str × Str => BeyondDS.tup [x.1,x.2]) f := by
  refine ⟨fun w => f (decodePair w), raw_of_poly (Poly.comp h poly_decodePair), ?_⟩
  intro x
  exact congrArg f (decodePair_tup x)

theorem pptSampler_pure_tup_two_of_native (f : Str × Str → Str) (h : Poly f) :
    PPTSampler (fun x : Str × Str => BeyondDS.tup [x.1,x.2]) (fun x => PMF.pure (f x)) := by
  let m : Str → Str := fun w => f (decodePair ((BeyondDS.untup w).getD 0 []))
  have hfirst : Poly (fun w : Str => (BeyondDS.untup w).getD 0 []) := by fun_prop
  refine ⟨m, 0, raw_of_poly (Poly.comp h (Poly.comp poly_decodePair hfirst)), ?_⟩
  intro x
  have he (c : Fin ((0 : Polynomial ℕ).eval (BeyondDS.tup [x.1,x.2]).length) → Bool) :
      m (BeyondDS.tup [BeyondDS.tup [x.1,x.2], List.ofFn c]) = f x := by
    simp [m]
  simp_rw [he]
  exact (PMF.map_const _ _).symm

end NativeTupleMachines

namespace TwoKeyTree

/-- Exact evaluation for the mission's framed evaluator contract, from a native expander. -/
theorem scheme_eval_polyTimeOn (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PolyTimeOn (fun x : Str × Str => BeyondDS.tup [x.1,x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).eval x.1 x.2) :=
  NativeTupleMachines.polyTimeOn_tup_two_of_native _
    (TwoKeyBundle.poly_bundle_eval (family g) (poly_evalCarrier g hg))

/-- Exact Sim2, using zero fair coins after a key has been produced by Sim1. -/
theorem scheme_sim2_pptSampler (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PPTSampler (fun x : Str × Str => BeyondDS.tup [x.1,x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).sim2 x.1 x.2) :=
  NativeTupleMachines.pptSampler_pure_tup_two_of_native _
    (TwoKeyBundle.poly_bundle_equivocate (family g) (poly_evalCarrier g hg))

end TwoKeyTree

end PPSLattice

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

/-- A projection of a uniformly sampled finite product is uniform. -/
theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice

namespace PPSLattice
namespace UniformCoins

theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

/-- A uniform sampler may reserve a polynomial upper bound on its fair-coin budget, provided
its native program uses only the stated number of coins on each coded input. -/
theorem PPTSampler.of_native_prefix {ι : Type} (code : ι → Str) (need : ι → ℕ) (law : ι → PMF Str)
    (f : Str × Str → Str) (hf : Poly f) (p : Polynomial ℕ)
    (hbound : ∀ a, need a ≤ p.eval (code a).length)
    (hprefix : ∀ a r, f (code a, r.take (need a)) = f (code a,r))
    (hlaw : ∀ a, law a = (PMF.uniformOfFintype (Fin (need a) → Bool)).map (fun r => f (code a,List.ofFn r))) :
    PPTSampler code law := by
  refine ⟨fun w => f (NativeTupleMachines.decodePair w), p,
    NativeTupleMachines.raw_of_poly (Poly.comp hf NativeTupleMachines.poly_decodePair), ?_⟩
  intro a
  change law a = (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map
    (fun c => f (NativeTupleMachines.decodePair (BeyondDS.tup [code a,List.ofFn c])))
  simp only [show ∀ w, NativeTupleMachines.decodePair (BeyondDS.tup [code a,w]) = (code a,w) from
    fun w => NativeTupleMachines.decodePair_tup (code a,w)]
  rw [hlaw, ← UniformCoins.map_prefix_of_le (hbound a), PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map)
  funext c
  change f (code a,List.ofFn (fun i : Fin (need a) => c (Fin.castLE (hbound a) i))) = f (code a,List.ofFn c)
  rw [← UniformCoins.ofFn_take_prefix (hbound a), hprefix]

end PPSLattice

namespace PPSLattice
namespace UniformCoins

private def consEquiv (α : Type) (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by simp

/-- Independent finite uniform draws can be packed as one uniformly sampled tuple. -/
theorem independent_map {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (n : ℕ) :
    TwoKeyBundle.independent ((PMF.uniformOfFintype α).map f) n =
      (PMF.uniformOfFintype (Fin n → α)).map (fun c => List.ofFn (f ∘ c)) := by
  induction n with
  | zero =>
    change PMF.pure [] = (PMF.uniformOfFintype (Fin 0 → α)).map (Function.const _ [])
    rw [PMF.map_const]
  | succ n ih =>
    rw [TwoKeyBundle.independent]
    have he : (fun c : Fin (n+1) → α => List.ofFn (f ∘ c)) =
        (fun p : α × (Fin n → α) => f p.1 :: List.ofFn (f ∘ p.2)) ∘ consEquiv α n := by
      funext c
      rw [List.ofFn_succ]
      rfl
    rw [he, ← PMF.map_comp, map_equiv, ← prod]
    rw [ih]
    simp [PMF.map, PMF.bind_bind, Function.comp_def]

end UniformCoins
end PPSLattice

namespace PPSLattice
namespace TwoKeyTree

def splitSeed (a b : ℕ) : Seed (a+b) ≃ Seed a × Seed b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def gridSeed (a b : ℕ) : Seed (a*b) ≃ (Fin a → Seed b) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

private def oneBit : Seed 1 ≃ Bool where
  toFun s := s 0
  invFun b := fun _ => b
  left_inv s := by funext i; exact congrArg s (Subsingleton.elim 0 i)
  right_inv _ := rfl

def nodeBitsEquiv (n : ℕ) : Seed (n+1) ≃ Node n :=
  (splitSeed n 1).trans (Equiv.prodCongr (Equiv.refl _) oneBit)

private def boolFin : Bool ≃ Fin 2 where
  toFun b := ⟨b.toNat, by cases b <;> decide⟩
  invFun j := decide (j.val = 1)
  left_inv b := by cases b <;> decide
  right_inv j := by fin_cases j <;> decide

private def maskIdxEquiv : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr boolFin boolFin).trans finProdFinEquiv

private def maskBitsEquiv (n : ℕ) : Seed (4*(n+1)) ≃ Mask n :=
  (gridSeed 4 (n+1)).trans ((Equiv.piCongrRight (fun _ => nodeBitsEquiv n)).trans
    ((Equiv.arrowCongr maskIdxEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)))

private abbrev keyBitsNeeded (n : ℕ) : ℕ := (n+1) + n*(4*(n+1))

private def honestBitsEquiv (n : ℕ) : Seed (keyBitsNeeded n) ≃ HonestCoins n :=
  (splitSeed (n+1) (n*(4*(n+1)))).trans
    (Equiv.prodCongr (nodeBitsEquiv n)
      ((gridSeed n (4*(n+1))).trans (Equiv.piCongrRight (fun _ => maskBitsEquiv n))))

def slice (w : Str) (off len : ℕ) : Str := (w.drop off).take len

@[fun_prop] theorem poly_slice : Poly (fun x : Str × ℕ × ℕ => slice x.1 x.2.1 x.2.2) :=
  Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd)))
    (Poly.comp Poly.snd Poly.snd))

theorem slice_grid {a b : ℕ} (w : Seed (a*b)) (i : Fin a) :
    slice (List.ofFn w) (i.val*b) b = List.ofFn (gridSeed a b w i) := by
  have hs : (i.val+1)*b ≤ a*b := Nat.mul_le_mul_right _ i.isLt
  have hl : b ≤ a*b-i.val*b := by rw [Nat.add_mul, Nat.one_mul] at hs; omega
  apply List.ext_getElem
  · simp [slice, Nat.min_eq_left hl]
  · intro j hj hj'
    simp only [slice, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    change _ = j + b * i.val
    ac_rfl

theorem splitSeed_take {a b : ℕ} (w : Seed (a+b)) :
    (List.ofFn w).take a = List.ofFn (splitSeed a b w).1 := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

theorem splitSeed_drop {a b : ℕ} (w : Seed (a+b)) :
    (List.ofFn w).drop a = List.ofFn (splitSeed a b w).2 := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_drop, List.getElem_ofFn]
    rfl

theorem nodeBitsEquiv_word {n : ℕ} (s : Seed (n+1)) :
    List.ofFn s = nodeWord (nodeBitsEquiv n s) := by
  have h := List.take_append_drop n (List.ofFn s)
  rw [splitSeed_take, splitSeed_drop] at h
  rw [← h]
  change List.ofFn ((splitSeed n 1 s).1) ++ List.ofFn ((splitSeed n 1 s).2) = _
  rw [List.ofFn_succ, List.ofFn_zero]
  rfl

theorem slice_slice (w : Str) (a b k l : ℕ) (hb : k+l ≤ b) :
    slice (slice w a b) k l = slice w (a+k) l := by
  unfold slice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

theorem slice_take (w : Str) (b k l : ℕ) (hb : k+l ≤ b) :
    slice (w.take b) k l = slice w k l := by
  simpa only [slice, List.drop_zero, Nat.zero_add] using slice_slice w 0 b k l hb

private def rawMaskWord (n : ℕ) (w : Str) : Str :=
  let b := n+1
  BeyondDS.tup [slice w 0 b, slice w b b, slice w (2*b) b, slice w (3*b) b]

@[fun_prop] private theorem poly_rawMaskWord : Poly (fun x : ℕ × Str => rawMaskWord x.1 x.2) := by
  unfold rawMaskWord
  dsimp only
  fun_prop

private theorem maskBitsEquiv_word {n : ℕ} (s : Seed (4*(n+1))) :
    rawMaskWord n (List.ofFn s) = layerWord (maskBitsEquiv n s) := by
  have h (j : Fin 4) : slice (List.ofFn s) (j.val * (n+1)) (n+1) =
      nodeWord (nodeBitsEquiv n (gridSeed 4 (n+1) s j)) := by rw [slice_grid, ← nodeBitsEquiv_word]
  have h0 := h (0 : Fin 4)
  have h1 := h (1 : Fin 4)
  have h2 := h (2 : Fin 4)
  have h3 := h (3 : Fin 4)
  simp only [Fin.val_zero, Nat.zero_mul] at h0
  simp only [Fin.val_one, Nat.one_mul] at h1
  change slice (List.ofFn s) (2*(n+1)) (n+1) = _ at h2
  change slice (List.ofFn s) (3*(n+1)) (n+1) = _ at h3
  unfold rawMaskWord
  dsimp only
  rw [h0,h1,h2,h3]
  rfl

private def rawHonestKey (nField coins : Str) : Str :=
  let n := BeyondDS.decNat nField
  let root := coins.take (n+1)
  let tail := coins.drop (n+1)
  let k := 4*(n+1)
  BeyondDS.tup (root :: (boundedRange nField n).map (fun j => rawMaskWord n (slice tail (j*k) k)))

@[fun_prop] private theorem poly_rawHonestKey : Poly (fun x : Str × Str => rawHonestKey x.1 x.2) := by
  unfold rawHonestKey
  dsimp only
  have hn : Poly (fun x : Str × Str => BeyondDS.decNat x.1) := Poly.comp BeyondDS.poly_decNat Poly.fst
  have h1 : Poly (fun _ : Str × Str => 1) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have h4 : Poly (fun _ : Str × Str => 4) := OAI.MetricKMedian.Binary.Automatic.Poly.const 4
  have hn1 : Poly (fun x : Str × Str => BeyondDS.decNat x.1+1) :=
    Poly.comp (f := fun y : ℕ × ℕ => y.1+y.2) Poly.nat_add (Poly.pair hn h1)
  have hk : Poly (fun x : Str × Str => 4*(BeyondDS.decNat x.1+1)) :=
    Poly.comp (f := fun a : ℕ × ℕ => a.1*a.2) Poly.nat_mul (Poly.pair h4 hn1)
  have hd : Poly (fun x : Str × Str => x.2.drop (BeyondDS.decNat x.1+1)) :=
    Poly.comp poly_drop (Poly.pair Poly.snd hn1)
  have hs : Poly (fun x : (Str × Str) × ℕ =>
      slice (x.1.2.drop (BeyondDS.decNat x.1.1+1)) (x.2*(4*(BeyondDS.decNat x.1.1+1))) (4*(BeyondDS.decNat x.1.1+1))) :=
    Poly.comp poly_slice (Poly.pair (Poly.comp hd Poly.fst)
      (Poly.pair (Poly.comp Poly.nat_mul (Poly.pair Poly.snd (Poly.comp hk Poly.fst))) (Poly.comp hk Poly.fst)))
  have hm : Poly (fun x : Str × Str => (boundedRange x.1 (BeyondDS.decNat x.1)).map (fun j =>
      rawMaskWord (BeyondDS.decNat x.1) (slice (x.2.drop (BeyondDS.decNat x.1+1))
        (j*(4*(BeyondDS.decNat x.1+1))) (4*(BeyondDS.decNat x.1+1))))) :=
    Poly.list_map (f := fun x j => rawMaskWord (BeyondDS.decNat x.1)
      (slice (x.2.drop (BeyondDS.decNat x.1+1)) (j*(4*(BeyondDS.decNat x.1+1))) (4*(BeyondDS.decNat x.1+1))))
      (Poly.comp poly_rawMaskWord (Poly.pair (Poly.comp hn Poly.fst) hs))
      (Poly.comp poly_boundedRange (Poly.pair Poly.fst hn))
  have hr : Poly (fun x : Str × Str => x.2.take (BeyondDS.decNat x.1+1)) :=
    Poly.comp poly_take (Poly.pair Poly.snd hn1)
  exact Poly.comp poly_tup (Poly.comp Poly.list_cons (Poly.pair hr hm))

private theorem rawHonestKey_prefix (nField coins : Str) :
    rawHonestKey nField (coins.take (keyBitsNeeded (BeyondDS.decNat nField))) = rawHonestKey nField coins := by
  unfold rawHonestKey keyBitsNeeded
  let n := BeyondDS.decNat nField
  let k := 4*(n+1)
  change BeyondDS.tup (((coins.take (n+1+n*k)).take (n+1)) :: _) = _
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, Nat.add_sub_cancel_left]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [boundedRange_of_le _ _ (BeyondDS.decNat_le_length _)] at hj
  have hjn := List.mem_range.mp hj
  have hh : j*k+k ≤ n*k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hjn
  rw [slice_take _ _ _ _ hh]

private theorem rawHonestKey_roundtrip (nField : Str) (n : ℕ) (hn : BeyondDS.decNat nField = n)
    (s : Seed (keyBitsNeeded n)) : rawHonestKey nField (List.ofFn s) =
      carrier (honestBitsEquiv n s).1 (List.ofFn (honestBitsEquiv n s).2) := by
  unfold rawHonestKey carrier
  rw [hn]
  dsimp only
  rw [boundedRange_of_le _ _ (hn ▸ BeyondDS.decNat_le_length nField),
    splitSeed_take (a:=n+1) (b:=n*(4*(n+1))) s, splitSeed_drop (a:=n+1) (b:=n*(4*(n+1))) s]
  let roots := (splitSeed (n+1) (n*(4*(n+1))) s).1
  let tail := (splitSeed (n+1) (n*(4*(n+1))) s).2
  change BeyondDS.tup (List.ofFn roots :: (List.range n).map
    (fun j => rawMaskWord n (slice (List.ofFn tail) (j*(4*(n+1))) (4*(n+1))))) =
    BeyondDS.tup (nodeWord (nodeBitsEquiv n roots) ::
      (List.ofFn (fun j : Fin n => maskBitsEquiv n (gridSeed n (4*(n+1)) tail j))).map layerWord)
  rw [← nodeBitsEquiv_word roots]
  apply congrArg (fun ts => BeyondDS.tup (List.ofFn roots :: ts))
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [slice_grid tail (⟨j,by simpa using hj⟩ : Fin n), maskBitsEquiv_word]

private def setupMachine (x : Str × Str) : Str :=
  let fields := BeyondDS.untup x.1
  let nField := fields.getD 0 []
  let loField := fields.getD 1 []
  let lo := BeyondDS.decNat loField
  let k := keyBitsNeeded (BeyondDS.decNat nField)
  TwoKeyBundle.normalKey ((boundedRange loField lo).map (fun j => rawHonestKey nField (slice x.2 (j*k) k)))

private theorem setupMachine_prefix (n lo : ℕ) (w : Str) :
    setupMachine (BeyondDS.tup [encNat n, encNat lo], w.take (lo*keyBitsNeeded n)) =
      setupMachine (BeyondDS.tup [encNat n, encNat lo], w) := by
  unfold setupMachine
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    BeyondDS.decNat_encNat_checked]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [boundedRange_of_le _ _ (by simp [encNat])] at hj
  have hh : j*keyBitsNeeded n+keyBitsNeeded n ≤ lo*keyBitsNeeded n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.mem_range.mp hj)
  rw [slice_take _ _ _ _ hh]

@[fun_prop] private theorem poly_keyBitsNeeded : Poly keyBitsNeeded := by
  unfold keyBitsNeeded
  fun_prop

@[fun_prop] private theorem poly_setupMachine : Poly setupMachine := by
  unfold setupMachine
  dsimp only
  let nfield (x : Str × Str) := (BeyondDS.untup x.1).getD 0 []
  let lfield (x : Str × Str) := (BeyondDS.untup x.1).getD 1 []
  let part (x : Str × Str) (j : ℕ) := rawHonestKey (nfield x)
    (slice x.2 (j*keyBitsNeeded (BeyondDS.decNat (nfield x))) (keyBitsNeeded (BeyondDS.decNat (nfield x))))
  have hpart : Poly (fun p : (Str × Str) × ℕ => part p.1 p.2) := by
    unfold part nfield
    fun_prop
  have hlo : Poly (fun x : Str × Str => boundedRange (lfield x) (BeyondDS.decNat (lfield x))) := by
    unfold lfield
    fun_prop
  have hnormal : Poly TwoKeyBundle.normalKey := by unfold TwoKeyBundle.normalKey; fun_prop
  exact Poly.comp hnormal (Poly.list_map hpart hlo)

private def setupInput (p : ℕ × ℕ) : Str := BeyondDS.tup [encNat p.1, encNat p.2]

private theorem honest_setup_law (g : ExpansionFamily) (n lo : ℕ) :
    (TwoKeyBundle.scheme (family g)).setup n lo =
      (PMF.uniformOfFintype (Seed (lo*keyBitsNeeded n))).map
        (fun r => setupMachine (setupInput (n,lo), List.ofFn r)) := by
  let e := (gridSeed lo (keyBitsNeeded n)).trans (Equiv.piCongrRight (fun _ => honestBitsEquiv n))
  let generate (p : Fin lo → HonestCoins n) :=
    TwoKeyBundle.normalKey (List.ofFn (fun j => carrier (p j).1 (List.ofFn (p j).2)))
  have he : (fun r : Seed (lo*keyBitsNeeded n) => setupMachine (setupInput (n,lo), List.ofFn r)) =
      generate ∘ e := by
    funext r
    unfold setupMachine setupInput
    simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
      BeyondDS.decNat_encNat_checked]
    rw [boundedRange_of_le _ _ (by simp [encNat])]
    apply congrArg TwoKeyBundle.normalKey
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [slice_grid r (⟨i,by simpa using hi⟩ : Fin lo),
        rawHonestKey_roundtrip _ n (BeyondDS.decNat_encNat_checked n)]
      rfl
  rw [he, ← PMF.map_comp, UniformCoins.map_equiv]
  change (TwoKeyBundle.independent (honest n) lo).map TwoKeyBundle.normalKey = _
  unfold honest
  rw [UniformCoins.independent_map, PMF.map_comp]
  rfl

/-- Honest Setup is an exact fair-coin polynomial-time sampler. -/
theorem scheme_setup_pptSampler (g : ExpansionFamily) :
    PPTSampler (fun x : ℕ × ℕ => BeyondDS.tup [encNat x.1, encNat x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).setup x.1 x.2) := by
  refine PPTSampler.of_native_prefix setupInput (fun p => p.2*keyBitsNeeded p.1) _
    setupMachine poly_setupMachine (5*Polynomial.X^3) ?_ ?_ ?_
  · intro p
    let L := (setupInput p).length
    have hl : L = 2*(p.1+p.2+4) := by
      unfold L setupInput
      rw [BeyondDS.tup_length_eq]
      simp [encNat]
      omega
    have h1 : p.1+1 ≤ L := by omega
    have h2 : p.2 ≤ L := by omega
    have h3 : 1+4*p.1 ≤ 5*L := by omega
    have hk : keyBitsNeeded p.1 ≤ L*(5*L) := by
      calc
        _ = (p.1+1)*(1+4*p.1) := by unfold keyBitsNeeded; ring
        _ ≤ _ := Nat.mul_le_mul h1 h3
    change p.2*keyBitsNeeded p.1 ≤ (5*Polynomial.X^3 : Polynomial ℕ).eval L
    calc
      _ ≤ L*(L*(5*L)) := Nat.mul_le_mul h2 hk
      _ = _ := by simp; ring
  · intro p w
    exact setupMachine_prefix p.1 p.2 w
  · intro p
    exact honest_setup_law g p.1 p.2

end TwoKeyTree
end PPSLattice

namespace PPSLattice
namespace TwoKeyTree

abbrev RawLayerCoins := RawNode × Str × RawNode
abbrev RawRoots := RawNode × RawNode

private def rawPairAfterTarget (coins : RawLayerCoins) : RawRoots :=
  (coins.1, (coins.2.1, !coins.1.2))

@[fun_prop] private theorem poly_rawPairAfterTarget : Poly rawPairAfterTarget := by
  unfold rawPairAfterTarget
  fun_prop

private def rawXorNode (a b : RawNode) : RawNode := (rawXor a.1 b.1, xor a.2 b.2)

@[fun_prop] private theorem poly_rawXorNode : Poly (fun x : RawNode × RawNode => rawXorNode x.1 x.2) := by
  have h : Poly (fun x : Str × Str => rawXor x.1 x.2) := by exact poly_rawXor
  have hb : Poly (fun x : Bool × Bool => xor x.1 x.2) := ⟨PolyProgram.boolXor⟩
  exact Poly.pair (Poly.comp (f := fun x : Str × Str => rawXor x.1 x.2) h
    (show Poly (fun x : RawNode × RawNode => (x.1.1,x.2.1)) from by fun_prop))
    (Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) hb
      (show Poly (fun x : RawNode × RawNode => (x.1.2,x.2.2)) from by fun_prop))

private def rawLayerMask (g : RawExpansion) (roots : RawRoots) (target : Bool) (coins : RawLayerCoins)
    (branch tag : Bool) : RawNode :=
  let p := if tag = roots.1.2 then roots.1 else roots.2
  let children := g p.1
  let raw := if branch then children.2 else children.1
  let desired := if branch = target then
    (if tag = roots.1.2 then (rawPairAfterTarget coins).1 else (rawPairAfterTarget coins).2) else coins.2.2
  rawXorNode raw desired

private abbrev LayerArgs := RawRoots × Bool × RawLayerCoins × Bool × Bool

@[fun_prop] private theorem poly_rawLayerMask (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : LayerArgs => rawLayerMask g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold rawLayerMask
  dsimp only
  have hb : Poly (fun z : Bool × Bool => decide (z.1=z.2)) := ⟨PolyProgram.boolEq⟩
  have htag : Poly (fun x : LayerArgs => decide (x.2.2.2.2=x.1.1.2)) := Poly.comp (g := fun x : LayerArgs => (x.2.2.2.2,x.1.1.2)) hb (by fun_prop)
  have hbranch : Poly (fun x : LayerArgs => decide (x.2.2.2.1=x.2.1)) := Poly.comp (g := fun x : LayerArgs => (x.2.2.2.1,x.2.1)) hb (by fun_prop)
  have hp : Poly (fun x : LayerArgs => if x.2.2.2.2=x.1.1.2 then x.1.1 else x.1.2) :=
    Poly.ite_prop htag (by fun_prop) (by fun_prop)
  have hchildren := Poly.comp hg (Poly.comp Poly.fst hp)
  have hraw : Poly (fun x : LayerArgs => if x.2.2.2.1 then
      (g (if x.2.2.2.2=x.1.1.2 then x.1.1 else x.1.2).1).2 else
      (g (if x.2.2.2.2=x.1.1.2 then x.1.1 else x.1.2).1).1) :=
    Poly.ite (by fun_prop) (Poly.comp Poly.snd hchildren) (Poly.comp Poly.fst hchildren)
  have hd : Poly (fun x : LayerArgs => rawPairAfterTarget x.2.2.1) :=
    Poly.comp poly_rawPairAfterTarget (by fun_prop)
  have hgoal : Poly (fun x : LayerArgs => if x.2.2.2.1=x.2.1 then
      (if x.2.2.2.2=x.1.1.2 then (rawPairAfterTarget x.2.2.1).1 else (rawPairAfterTarget x.2.2.1).2)
      else x.2.2.1.2.2) :=
    Poly.ite_prop hbranch (Poly.ite_prop htag (Poly.comp Poly.fst hd) (Poly.comp Poly.snd hd)) (by fun_prop)
  exact Poly.comp poly_rawXorNode (Poly.pair hraw hgoal)

private def rawLayer (g : RawExpansion) (p : RawRoots) (b : Bool) (r : RawLayerCoins) : RawMask :=
  [rawLayerMask g p b r false false, rawLayerMask g p b r false true,
    rawLayerMask g p b r true false, rawLayerMask g p b r true true]

@[fun_prop] private theorem poly_rawLayer (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawRoots × Bool × RawLayerCoins => rawLayer g x.1 x.2.1 x.2.2) := by
  unfold rawLayer
  have f (b t : Bool) : Poly (fun x : RawRoots × Bool × RawLayerCoins => rawLayerMask g x.1 x.2.1 x.2.2 b t) := by
    let c (b : Bool) : Poly (fun _ : RawRoots × Bool × RawLayerCoins => b) :=
      OAI.MetricKMedian.Binary.Automatic.Poly.const b
    exact Poly.comp (g := fun x : RawRoots × Bool × RawLayerCoins => (x.1,x.2.1,x.2.2,b,t))
      (poly_rawLayerMask g hg) (Poly.pair Poly.fst (Poly.pair (Poly.comp Poly.fst Poly.snd) (Poly.pair
      (Poly.comp Poly.snd Poly.snd) (Poly.pair (c b) (c t)))))
  let nil : Poly (fun _ : RawRoots × Bool × RawLayerCoins => ([] : RawMask)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const []
  let add {f : RawRoots × Bool × RawLayerCoins → RawNode}
      {xs : RawRoots × Bool × RawLayerCoins → RawMask} (hf : Poly f) (hxs : Poly xs) :
      Poly (fun x => f x :: xs x) := Poly.comp Poly.list_cons (Poly.pair hf hxs)
  exact add (f false false) (add (f false true) (add (f true false) (add (f true true) nil)))

private def rawDefaultCoins : RawLayerCoins := (([],false),[],([],false))

private def rawRootsAt (roots : RawRoots) (coins : List RawLayerCoins) (j : ℕ) : RawRoots :=
  if j = 0 then roots else rawPairAfterTarget (coins.getD (j-1) rawDefaultCoins)

@[fun_prop] private theorem poly_rawRootsAt :
    Poly (fun x : RawRoots × List RawLayerCoins × ℕ => rawRootsAt x.1 x.2.1 x.2.2) := by
  unfold rawRootsAt
  fun_prop

abbrev MaskGenArgs := RawRoots × List RawLayerCoins × Str

/-- The states at depth j are fixed by the preceding sampled layer, so mask generation
can evaluate all of its transition work using a single list map. -/
def rawGenerateMasks (g : RawExpansion) (x : MaskGenArgs) : List RawMask :=
  (List.range x.2.2.length).map fun j => rawLayer g (rawRootsAt x.1 x.2.1 j)
      (x.2.2.getD j false) (x.2.1.getD j rawDefaultCoins)

@[fun_prop] theorem poly_rawGenerateMasks (g : RawExpansion) (hg : Poly g) :
    Poly (rawGenerateMasks g) := by
  unfold rawGenerateMasks
  let fields (p : MaskGenArgs × ℕ) : RawRoots × Bool × RawLayerCoins :=
    (rawRootsAt p.1.1 p.1.2.1 p.2, p.1.2.2.getD p.2 false, p.1.2.1.getD p.2 rawDefaultCoins)
  have hf : Poly fields := by unfold fields; fun_prop
  have ht : Poly (fun x : MaskGenArgs => List.range x.2.2.length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (Poly.comp Poly.snd Poly.snd)
  exact Poly.list_map (f := fun x j => (fun y : RawRoots × Bool × RawLayerCoins => rawLayer g y.1 y.2.1 y.2.2)
    (fields (x,j))) (Poly.comp (poly_rawLayer g hg) hf) ht

def toRawCoins {n : ℕ} (r : LayerCoins n) : RawLayerCoins :=
  (toRaw r.1, List.ofFn r.2.1, toRaw r.2.2)

private theorem rawLayerMask_roundtrip (g : ExpansionFamily) {n : ℕ} (s t : Node n) (b a tag : Bool)
    (r : LayerCoins n) :
    rawLayerMask (nativeExpand (expansionWord g)) (toRaw s,toRaw t) b (toRawCoins r) a tag =
      toRaw (layer (g n) s t b r a tag) := by
  have hs : nativeExpand (expansionWord g) (toRaw s).1 =
      (toRaw (g n s.1 false), toRaw (g n s.1 true)) := nativeExpand_roundtrip g s.1
  have ht : nativeExpand (expansionWord g) (toRaw t).1 =
      (toRaw (g n t.1 false), toRaw (g n t.1 true)) := nativeExpand_roundtrip g t.1
  have hcoins : rawPairAfterTarget (toRawCoins r) = (toRaw r.1,toRaw (targetRight r)) := rfl
  have hoff : (toRawCoins r).2.2 = toRaw r.2.2 := rfl
  unfold rawLayerMask layer
  dsimp only
  simp only [show (toRaw s).2 = s.2 from rfl]
  by_cases h : tag = s.2
  · cases a <;> cases b <;> simp [h, hs, hcoins, hoff, rawXorNode]
  · cases a <;> cases b <;> simp [h, ht, hcoins, hoff, rawXorNode]

private theorem rawLayer_roundtrip (g : ExpansionFamily) {n : ℕ} (s t : Node n) (b : Bool)
    (r : LayerCoins n) :
    rawLayer (nativeExpand (expansionWord g)) (toRaw s,toRaw t) b (toRawCoins r) =
      toRawMask (layer (g n) s t b r) := by
  simp only [rawLayer, rawLayerMask_roundtrip, toRawMask]

private theorem rawGenerateMasks_cons (g : RawExpansion) (p : RawRoots) (r : RawLayerCoins)
    (rs : List RawLayerCoins) (b : Bool) (bs : Str) :
    rawGenerateMasks g (p, r::rs, b::bs) =
      rawLayer g p b r :: rawGenerateMasks g (rawPairAfterTarget r, rs, bs) := by
  unfold rawGenerateMasks
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  change rawLayer g (rawRootsAt p (r::rs) 0) ((b::bs).getD 0 false) ((r::rs).getD 0 rawDefaultCoins) :: _ = _
  simp only [rawRootsAt, if_pos rfl, List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  apply congrArg (fun f => (List.range bs.length).map f)
  funext j
  cases j <;> simp [Function.comp_def, rawRootsAt]

/-- The fold-free machine plan generates the same masks as the mathematical fixed-coin
construction whenever the coin list has one entry for each target bit. -/
theorem rawGenerateMasks_roundtrip (g : ExpansionFamily) {n : ℕ} (s t : Node n)
    (word : Str) (coins : List (LayerCoins n)) (h : coins.length = word.length) :
    rawGenerateMasks (nativeExpand (expansionWord g)) ((toRaw s,toRaw t),coins.map toRawCoins,word) =
      (masks (g n) s t word coins).map toRawMask := by
  induction word generalizing s t coins with
  | nil => rfl
  | cons b bs ih =>
    cases coins with
    | nil => simp at h
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      change rawGenerateMasks _ ((toRaw s,toRaw t),toRawCoins r :: rs.map toRawCoins,b::bs) = _
      rw [rawGenerateMasks_cons, rawLayer_roundtrip]
      change toRawMask (layer (g n) s t b r) ::
        rawGenerateMasks _ ((toRaw r.1,toRaw (targetRight r)),rs.map toRawCoins,bs) = _
      rw [ih _ _ _ h]
      rfl

end TwoKeyTree
end PPSLattice

namespace PPSLattice
namespace TwoKeyTree

private abbrev layerDemand (n : ℕ) : ℕ := (n+1) + (n+(n+1))
private abbrev pairRootDemand (n : ℕ) : ℕ := n+(n+1)
private abbrev pairKeyDemand (n d : ℕ) : ℕ := pairRootDemand n + d * layerDemand n

@[fun_prop] private theorem poly_layerDemand : Poly layerDemand := by unfold layerDemand; fun_prop
@[fun_prop] private theorem poly_pairRootDemand : Poly pairRootDemand := by unfold pairRootDemand; fun_prop
@[fun_prop] private theorem poly_pairKeyDemand : Poly (fun x : ℕ × ℕ => pairKeyDemand x.1 x.2) := by
  unfold pairKeyDemand
  fun_prop

private def layerCoinsEquiv (n : ℕ) : Seed (layerDemand n) ≃ LayerCoins n :=
  (splitSeed (n+1) (n+(n+1))).trans (Equiv.prodCongr (nodeBitsEquiv n)
    ((splitSeed n (n+1)).trans (Equiv.prodCongr (Equiv.refl _) (nodeBitsEquiv n))))

private def pairRootEquiv (n : ℕ) : Seed (pairRootDemand n) ≃ Seed n × Seed n × Bool :=
  (splitSeed n (n+1)).trans (Equiv.prodCongr (Equiv.refl _) (nodeBitsEquiv n))

private def pairCoinsEquiv (n d : ℕ) : Seed (pairKeyDemand n d) ≃ PairCoins n d :=
  (splitSeed (pairRootDemand n) (d * layerDemand n)).trans
    ((Equiv.prodCongr (pairRootEquiv n)
      ((gridSeed d (layerDemand n)).trans (Equiv.piCongrRight (fun _ => layerCoinsEquiv n)))).trans
      ((Equiv.prodAssoc (Seed n) (Seed n × Bool) (Fin d → LayerCoins n)).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc (Seed n) Bool (Fin d → LayerCoins n)))))

private def rawNodeFromWord (n : ℕ) (w : Str) : RawNode := (w.take n,w.getD n false)

@[fun_prop] private theorem poly_rawNodeFromWord : Poly (fun x : ℕ × Str => rawNodeFromWord x.1 x.2) := by
  exact Poly.pair (Poly.comp poly_take (Poly.pair Poly.snd Poly.fst))
    (Poly.comp (poly_getD false) (Poly.pair Poly.snd Poly.fst))

private theorem rawNodeFromWord_nodeBitsEquiv (n : ℕ) (w : Seed (n+1)) :
    rawNodeFromWord n (List.ofFn w) = toRaw (nodeBitsEquiv n w) := by
  rw [nodeBitsEquiv_word]
  unfold rawNodeFromWord toRaw nodeWord
  rw [List.take_left' List.length_ofFn, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
    Nat.sub_self]
  rfl

private def rawC (n : ℕ) (w : Str) : RawLayerCoins :=
  let k := n+1
  let rest := w.drop k
  (rawNodeFromWord n (w.take k), rest.take n, rawNodeFromWord n (rest.drop n))

@[fun_prop] private theorem poly_rawC : Poly (fun x : ℕ × Str => rawC x.1 x.2) := by
  unfold rawC
  dsimp only
  have h1 : Poly (fun _ : ℕ × Str => 1) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have hk : Poly (fun x : ℕ × Str => x.1+1) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1+x.2) Poly.nat_add (Poly.pair Poly.fst h1)
  have hd : Poly (fun x : ℕ × Str => x.2.drop (x.1+1)) := Poly.comp poly_drop (Poly.pair Poly.snd hk)
  exact Poly.pair (Poly.comp poly_rawNodeFromWord (Poly.pair Poly.fst
    (Poly.comp poly_take (Poly.pair Poly.snd hk)))) (Poly.pair
      (Poly.comp poly_take (Poly.pair hd Poly.fst))
      (Poly.comp poly_rawNodeFromWord (Poly.pair Poly.fst (Poly.comp poly_drop (Poly.pair hd Poly.fst)))))

private theorem rawC_roundtrip (n : ℕ) (w : Seed (layerDemand n)) :
    rawC n (List.ofFn w) = toRawCoins (layerCoinsEquiv n w) := by
  unfold rawC
  dsimp only
  rw [splitSeed_take (a:=n+1), splitSeed_drop (a:=n+1), splitSeed_take (a:=n), splitSeed_drop (a:=n),
    rawNodeFromWord_nodeBitsEquiv, rawNodeFromWord_nodeBitsEquiv]
  rfl

private def rawPairRoots (n : ℕ) (w : Str) : RawRoots :=
  let left := w.take n
  let right := rawNodeFromWord n (w.drop n)
  ((left,right.2),(right.1,!right.2))

@[fun_prop] private theorem poly_rawPairRoots : Poly (fun x : ℕ × Str => rawPairRoots x.1 x.2) := by
  unfold rawPairRoots
  dsimp only
  have hl : Poly (fun x : ℕ × Str => x.2.take x.1) := Poly.comp poly_take (Poly.pair Poly.snd Poly.fst)
  have hr : Poly (fun x : ℕ × Str => rawNodeFromWord x.1 (x.2.drop x.1)) :=
    Poly.comp poly_rawNodeFromWord (Poly.pair Poly.fst (Poly.comp poly_drop (Poly.pair Poly.snd Poly.fst)))
  exact Poly.pair (Poly.pair hl (Poly.comp Poly.snd hr))
    (Poly.pair (Poly.comp Poly.fst hr) (Poly.comp Poly.bool_not (Poly.comp Poly.snd hr)))

private theorem rawPairRoots_roundtrip (n : ℕ) (r : Seed (pairRootDemand n)) :
    rawPairRoots n (List.ofFn r) =
      (toRaw ((pairRootEquiv n r).1,(pairRootEquiv n r).2.2),
        toRaw ((pairRootEquiv n r).2.1, !(pairRootEquiv n r).2.2)) := by
  unfold rawPairRoots
  dsimp only
  rw [splitSeed_take (a:=n), splitSeed_drop (a:=n), rawNodeFromWord_nodeBitsEquiv]
  rfl

private def rawNodeWord (x : RawNode) : Str := x.1 ++ [x.2]

@[fun_prop] private theorem poly_rawNodeWord : Poly rawNodeWord := by unfold rawNodeWord; fun_prop

private def rawLayerWord (x : RawMask) : Str := BeyondDS.tup (x.map rawNodeWord)

@[fun_prop] private theorem poly_rawLayerWord : Poly rawLayerWord := by
  unfold rawLayerWord
  exact Poly.comp poly_tup (Poly.list_map (f := fun (_ : RawMask) p => rawNodeWord p)
    (Poly.comp poly_rawNodeWord Poly.snd) Poly.identity)

private def rawCarrierWord (p : RawNode) (xs : List RawMask) : Str :=
  BeyondDS.tup (rawNodeWord p :: xs.map rawLayerWord)

@[fun_prop] private theorem poly_rawCarrierWord : Poly (fun x : RawNode × List RawMask => rawCarrierWord x.1 x.2) := by
  unfold rawCarrierWord
  exact Poly.comp poly_tup (Poly.comp Poly.list_cons (Poly.pair (Poly.comp poly_rawNodeWord Poly.fst)
    (Poly.list_map (f := fun (_ : RawNode × List RawMask) p => rawLayerWord p)
      (Poly.comp poly_rawLayerWord Poly.snd) Poly.snd)))

private theorem rawCarrierWord_roundtrip {n : ℕ} (p : Node n) (xs : List (Mask n)) :
    rawCarrierWord (toRaw p) (xs.map toRawMask) = carrier p xs := by
  unfold rawCarrierWord carrier
  have he : (fun m : Mask n => rawLayerWord (toRawMask m)) = layerWord := by funext m; rfl
  simp only [List.map_map, Function.comp_def, he]
  rfl

private def rawPairFromCoinBits (expand : RawExpansion) (n : ℕ) (target coins : Str) : Str × Str :=
  let roots := rawPairRoots n (coins.take (pairRootDemand n))
  let rest := coins.drop (pairRootDemand n)
  let k := layerDemand n
  let layers := (List.range target.length).map (fun j => rawC n (slice rest (j*k) k))
  let shared := rawGenerateMasks expand (roots,layers,target)
  (rawCarrierWord roots.1 shared, rawCarrierWord roots.2 shared)

private abbrev PairArgs := ℕ × Str × Str

private theorem poly_rawPairFromCoinBits (expand : RawExpansion) (h : Poly expand) :
    Poly (fun x : PairArgs => rawPairFromCoinBits expand x.1 x.2.1 x.2.2) := by
  let roots (x : PairArgs) := rawPairRoots x.1 (x.2.2.take (pairRootDemand x.1))
  let block (x : PairArgs) (j : ℕ) := rawC x.1
    (slice (x.2.2.drop (pairRootDemand x.1)) (j*layerDemand x.1) (layerDemand x.1))
  let layers (x : PairArgs) := (List.range x.2.1.length).map (block x)
  let shared (x : PairArgs) := rawGenerateMasks expand (roots x, layers x, x.2.1)
  have hN : Poly (Prod.fst : PairArgs → ℕ) := Poly.fst
  have hCoin : Poly (fun x : PairArgs => x.2.2) := Poly.comp Poly.snd Poly.snd
  have hRoot := Poly.comp poly_pairRootDemand hN
  have hroot : Poly roots := Poly.comp (f := fun z : ℕ × Str => rawPairRoots z.1 z.2)
    poly_rawPairRoots (Poly.pair hN (Poly.comp poly_take (Poly.pair hCoin hRoot)))
  have hWidth := Poly.comp poly_layerDemand hN
  have hTail := Poly.comp poly_drop (Poly.pair hCoin hRoot)
  have hSkipped : Poly (fun x : PairArgs × ℕ => x.2*layerDemand x.1.1) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1*p.2) Poly.nat_mul (Poly.pair Poly.snd (Poly.comp hWidth Poly.fst))
  have hSlice := Poly.comp poly_slice (Poly.pair (Poly.comp hTail Poly.fst)
    (Poly.pair hSkipped (Poly.comp hWidth Poly.fst)))
  have hargs : Poly (fun x : PairArgs × ℕ => block x.1 x.2) :=
    Poly.comp (f := fun z : ℕ × Str => rawC z.1 z.2) poly_rawC (Poly.pair (Poly.comp hN Poly.fst) hSlice)
  have hx : Poly (fun x : PairArgs => x.2.1) := Poly.comp Poly.fst Poly.snd
  have hindices : Poly (fun x : PairArgs => List.range x.2.1.length) :=
    Poly.comp (f := fun t : Str => List.range t.length) Poly.list_indices hx
  have hlay : Poly layers := Poly.list_map (f := block) hargs hindices
  have hg : Poly shared := Poly.comp (poly_rawGenerateMasks expand h) (Poly.pair hroot (Poly.pair hlay hx))
  change Poly (fun x : PairArgs => (rawCarrierWord (roots x).1 (shared x), rawCarrierWord (roots x).2 (shared x)))
  exact Poly.pair (Poly.comp (f := fun p : RawNode × List RawMask => rawCarrierWord p.1 p.2)
    poly_rawCarrierWord (Poly.pair (Poly.comp Poly.fst hroot) hg))
    (Poly.comp (f := fun p : RawNode × List RawMask => rawCarrierWord p.1 p.2)
      poly_rawCarrierWord (Poly.pair (Poly.comp Poly.snd hroot) hg))

private theorem rawPairFromCoinBits_roundtrip (g : ExpansionFamily) (n : ℕ) (target : Str)
    (w : Seed (pairKeyDemand n target.length)) :
    rawPairFromCoinBits (nativeExpand (expansionWord g)) n target (List.ofFn w) =
      pairFromCoins g n target (pairCoinsEquiv n target.length w) := by
  unfold rawPairFromCoinBits
  dsimp only
  rw [splitSeed_take (a:=pairRootDemand n), splitSeed_drop (a:=pairRootDemand n), rawPairRoots_roundtrip]
  let q := (splitSeed (pairRootDemand n) (target.length*layerDemand n) w).2
  let p := pairCoinsEquiv n target.length w
  have hl : (List.range target.length).map (fun j => rawC n (slice (List.ofFn q) (j*layerDemand n) (layerDemand n))) =
      (List.ofFn p.2.2.2).map toRawCoins := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [slice_grid q (⟨i,by simpa using hi⟩ : Fin target.length), rawC_roundtrip]
      rfl
  rw [hl]
  unfold pairFromCoins
  dsimp only
  change (rawCarrierWord _ (rawGenerateMasks _ ((toRaw (_, _),toRaw (_, !_)), _, target)),
    rawCarrierWord _ (rawGenerateMasks _ ((toRaw (_, _),toRaw (_, !_)), _, target))) = _
  rw [rawGenerateMasks_roundtrip _ _ _ _ _ List.length_ofFn]
  rw [rawCarrierWord_roundtrip, rawCarrierWord_roundtrip]
  rfl

private theorem rawPairFromCoinBits_prefix (expand : RawExpansion) (n : ℕ) (target coins : Str) :
    rawPairFromCoinBits expand n target (coins.take (pairKeyDemand n target.length)) =
      rawPairFromCoinBits expand n target coins := by
  unfold rawPairFromCoinBits pairKeyDemand
  dsimp only
  let a := pairRootDemand n
  let b := layerDemand n
  have ht : (coins.take (a+target.length*b)).take a = coins.take a := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
  have hd : (coins.take (a+target.length*b)).drop a = (coins.drop a).take (target.length*b) := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [ht,hd]
  have hh : (List.range target.length).map (fun j => rawC n (slice ((coins.drop a).take (target.length*b)) (j*b) b)) =
      (List.range target.length).map (fun j => rawC n (slice (coins.drop a) (j*b) b)) := by
    apply List.map_congr_left
    intro j hj
    have hb : j*b+b ≤ target.length*b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hj)
    rw [slice_take _ _ _ _ hb]
  rw [hh]

private def sim1Machine (expand : RawExpansion) (x : Str × Str) : Str :=
  let fs := BeyondDS.untup x.1
  let n := BeyondDS.decNat (fs.getD 0 [])
  let lfield := fs.getD 1 []
  let lo := BeyondDS.decNat lfield
  let target := fs.getD 2 []
  let k := pairKeyDemand n target.length
  TwoKeyBundle.equivKey target ((boundedRange lfield lo).map fun j => rawPairFromCoinBits expand n target (slice x.2 (j*k) k))

private theorem poly_sim1Machine (expand : RawExpansion) (h : Poly expand) : Poly (sim1Machine expand) := by
  unfold sim1Machine
  dsimp only
  let n (x : Str × Str) := BeyondDS.decNat ((BeyondDS.untup x.1).getD 0 [])
  let lfield (x : Str × Str) := (BeyondDS.untup x.1).getD 1 []
  let target (x : Str × Str) := (BeyondDS.untup x.1).getD 2 []
  let k (x : Str × Str) := pairKeyDemand (n x) (target x).length
  have hn : Poly n := by unfold n; fun_prop
  have ht : Poly target := by unfold target; fun_prop
  have hk : Poly k := Poly.comp poly_pairKeyDemand (Poly.pair hn (Poly.comp Poly.list_length ht))
  have hlo : Poly (fun x : Str × Str => boundedRange (lfield x) (BeyondDS.decNat (lfield x))) := by
    unfold lfield
    fun_prop
  have hp : Poly (fun p : (Str × Str) × ℕ =>
      rawPairFromCoinBits expand (n p.1) (target p.1) (slice p.1.2 (p.2*k p.1) (k p.1))) :=
    Poly.comp (poly_rawPairFromCoinBits expand h) (Poly.pair (Poly.comp hn Poly.fst)
      (Poly.pair (Poly.comp ht Poly.fst) (Poly.comp poly_slice
        (Poly.pair (Poly.comp Poly.snd Poly.fst) (Poly.pair (Poly.comp Poly.nat_mul
          (Poly.pair Poly.snd (Poly.comp hk Poly.fst))) (Poly.comp hk Poly.fst))))))
  let pf := fun x : Str × List (Str × Str) => TwoKeyBundle.equivKey x.1 x.2
  have he : Poly pf := by
    unfold pf TwoKeyBundle.equivKey
    have hpair : Poly TwoKeyBundle.pairCode := by unfold TwoKeyBundle.pairCode; fun_prop
    have hlist : Poly (fun x : Str × List (Str × Str) => x.2.map TwoKeyBundle.pairCode) :=
      Poly.list_map (f := fun (_ : Str × List (Str × Str)) p => TwoKeyBundle.pairCode p)
        (Poly.comp hpair Poly.snd) Poly.snd
    have htup := Poly.comp poly_tup hlist
    let nil : Poly (fun _ : Str × List (Str × Str) => ([] : List Str)) :=
      OAI.MetricKMedian.Binary.Automatic.Poly.const []
    let wrap {q : (Str × List (Str × Str)) → Str} {qs : (Str × List (Str × Str)) → List Str}
        (hq : Poly q) (hqs : Poly qs) : Poly (fun x => q x :: qs x) :=
      Poly.comp Poly.list_cons (Poly.pair hq hqs)
    exact Poly.comp poly_tup (wrap (OAI.MetricKMedian.Binary.Automatic.Poly.const [true])
      (wrap Poly.fst (wrap htup nil)))
  have hpm := Poly.list_map (f := fun x j => rawPairFromCoinBits expand (n x) (target x)
      (slice x.2 (j*k x) (k x))) hp hlo
  exact Poly.comp (f := pf) he (Poly.pair ht hpm)

private def sim1Input (p : ℕ × ℕ × Str) : Str := BeyondDS.tup [encNat p.1, encNat p.2.1, p.2.2]

private theorem sim1Machine_prefix (expand : RawExpansion) (n lo : ℕ) (target w : Str) :
    sim1Machine expand (sim1Input (n,lo,target), w.take (lo*pairKeyDemand n target.length)) =
      sim1Machine expand (sim1Input (n,lo,target), w) := by
  unfold sim1Machine sim1Input
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [boundedRange_of_le _ _ (by simp [encNat])] at hj
  have hh : j*pairKeyDemand n target.length+pairKeyDemand n target.length ≤ lo*pairKeyDemand n target.length := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.mem_range.mp hj)
  rw [slice_take _ _ _ _ hh]

private theorem sim1_exact_law (g : ExpansionFamily) (n lo : ℕ) (target : Str) :
    (TwoKeyBundle.scheme (family g)).sim1 n lo target =
      (PMF.uniformOfFintype (Seed (lo*pairKeyDemand n target.length))).map (fun r =>
        sim1Machine (nativeExpand (expansionWord g)) (sim1Input (n,lo,target), List.ofFn r)) := by
  let e := (gridSeed lo (pairKeyDemand n target.length)).trans
    (Equiv.piCongrRight (fun _ => pairCoinsEquiv n target.length))
  let gen (p : Fin lo → PairCoins n target.length) :=
    TwoKeyBundle.equivKey target (List.ofFn fun j => pairFromCoins g n target (p j))
  have h : (fun r : Seed (lo*pairKeyDemand n target.length) =>
      sim1Machine (nativeExpand (expansionWord g)) (sim1Input (n,lo,target), List.ofFn r)) = gen ∘ e := by
    funext r
    unfold sim1Machine sim1Input
    simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked]
    rw [boundedRange_of_le _ _ (by simp [encNat])]
    apply congrArg (TwoKeyBundle.equivKey target)
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [slice_grid r (⟨i,by simpa using hi⟩ : Fin lo), rawPairFromCoinBits_roundtrip]
      rfl
  rw [h, ← PMF.map_comp, UniformCoins.map_equiv]
  change (TwoKeyBundle.independent (equiv g n target) lo).map (TwoKeyBundle.equivKey target) = _
  unfold equiv
  rw [UniformCoins.independent_map, PMF.map_comp]
  rfl

/-- Sim1 is an exact finite fair-coin polynomial-time sampler. -/
theorem scheme_sim1_pptSampler (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PPTSampler (fun x : ℕ × ℕ × Str => BeyondDS.tup [encNat x.1, encNat x.2.1, x.2.2])
      (fun x => (TwoKeyBundle.scheme (family g)).sim1 x.1 x.2.1 x.2.2) := by
  refine PPTSampler.of_native_prefix sim1Input (fun x => x.2.1*pairKeyDemand x.1 x.2.2.length) _
    _ (poly_sim1Machine _ (poly_nativeExpand _ hg)) (8*Polynomial.X^3) ?_ ?_ ?_
  · intro p
    let L := (sim1Input p).length
    have hl : L = 2*(p.1+p.2.1+p.2.2.length+5) := by
      unfold L sim1Input
      rw [BeyondDS.tup_length_eq]
      simp [encNat]
      omega
    have hlo : p.2.1 ≤ L := by omega
    have hdepth : p.2.2.length ≤ L := by omega
    have hbase : 1 ≤ L := by omega
    have hroot : pairRootDemand p.1 ≤ 3*L := by unfold pairRootDemand; omega
    have hlayer : layerDemand p.1 ≤ 5*L := by unfold layerDemand; omega
    have hk : pairKeyDemand p.1 p.2.2.length ≤ 8*L^2 := by
      unfold pairKeyDemand
      have hprod := Nat.mul_le_mul hdepth hlayer
      have hL : L ≤ L*L := by simpa using Nat.mul_le_mul_left L hbase
      nlinarith
    change _ ≤ (8*Polynomial.X^3 : Polynomial ℕ).eval L
    calc
      _ ≤ L*(8*L^2) := Nat.mul_le_mul hlo hk
      _ = _ := by simp; ring
  · intro p w
    exact sim1Machine_prefix _ p.1 p.2.1 p.2.2 w
  · intro p
    exact sim1_exact_law g p.1 p.2.1 p.2.2

end TwoKeyTree
end PPSLattice

open PPSLattice

theorem solution (g : TwoKeyTree.ExpansionFamily)
    (hg : PolyTimeComputable (TwoKeyTree.expansionWord g)) :
    (TwoKeyBundle.scheme (TwoKeyTree.family g)).Efficient := by
  have h := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hg
  exact ⟨TwoKeyTree.scheme_setup_pptSampler g, TwoKeyTree.scheme_eval_polyTimeOn g h,
    TwoKeyTree.scheme_sim1_pptSampler g h, TwoKeyTree.scheme_sim2_pptSampler g h⟩
