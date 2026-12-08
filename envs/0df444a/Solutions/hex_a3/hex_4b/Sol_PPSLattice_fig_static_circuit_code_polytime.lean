-- Prove2me | solution 1 for PPSLattice.fig_static_circuit_code_polytime
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:37:56.434846+00:00
-- url     : https://prove2.me/submissions/9bfb5b61-edac-4df7-b1b5-a62eb5971a23

import Definitions.hex_13.hex_62.Def_PPSLattice_FigStaticCircuit
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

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

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q-1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply Nat.le_antisymm
    · apply Nat.clog_le_of_le_pow
      have h := Nat.lt_size_self (q-1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (by decide : 1 < 2) q
      omega

@[fun_prop] theorem poly_clog_two : Poly (Nat.clog 2) := by
  refine ⟨(((PolyProgram.identity Nat.bits).fanout (PolyProgram.constant Nat.bits Nat.bits 1)).comp
    PolyProgram.natSub |>.comp PolyProgram.natSize).congr _ ?_⟩
  intro q
  exact (clog_two_eq_size_pred q).symm

end PPSLattice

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

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

/-- Construct a clock with squared length, without any large binary-to-unary expansion. -/
def squareClock (w : Str) : Str := w.flatMap fun _ => w

@[simp] theorem length_squareClock (w : Str) : (squareClock w).length = w.length * w.length := by
  have he (xs : Str) : (xs.flatMap fun _ => w).length = xs.length*w.length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  exact he w

@[fun_prop] theorem poly_squareClock : Poly squareClock := by
  unfold squareClock
  fun_prop

def cubeClock (w : Str) : Str := w.flatMap fun _ => squareClock w

@[simp] theorem length_cubeClock (w : Str) : (cubeClock w).length = w.length^3 := by
  have he (xs : Str) : (xs.flatMap fun _ => squareClock w).length = xs.length*(squareClock w).length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  unfold cubeClock
  rw [he, length_squareClock]
  ring

@[fun_prop] theorem poly_cubeClock : Poly cubeClock := by
  unfold cubeClock
  fun_prop

/-- Write the first test bits of a number, using a clock as the output length bound. -/
def boundedFixedBits (clock : Str) (n x : ℕ) : Str :=
  (boundedRange clock n).map x.testBit

theorem boundedFixedBits_of_le (clock : Str) (n x : ℕ) (h : n ≤ clock.length) :
    boundedFixedBits clock n x = AvoidPlast.fixedBits n x := by
  simp only [boundedFixedBits, boundedRange_of_le _ _ h, AvoidPlast.fixedBits]

@[fun_prop] theorem poly_boundedFixedBits :
    Poly (fun x : Str × ℕ × ℕ => boundedFixedBits x.1 x.2.1 x.2.2) := by
  unfold boundedFixedBits
  fun_prop

end PPSLattice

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

namespace PPSLattice

private theorem decBin_lt_pow_length (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length+1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

theorem clog_decBin_le_length (w : Str) : Nat.clog 2 (decBin w) ≤ w.length :=
  Nat.clog_le_of_le_pow (decBin_lt_pow_length w).le

theorem figInputLen_le_length_pow (w : Str) : figInputLen w ≤ w.length^4 := by
  unfold figInputLen
  let fs := BeyondDS.untup w
  let n := BeyondDS.decNat (fs.getD 2 [])
  let Q := Nat.clog 2 (decBin (fs.getD 3 []))
  change n * (n * Q) * Q ≤ w.length^4
  have hn := (BeyondDS.decNat_le_length (fs.getD 2 [])).trans (BeyondDS.untup_field_length_le w 2)
  have hQ := (clog_decBin_le_length (fs.getD 3 [])).trans (BeyondDS.untup_field_length_le w 3)
  calc
    _ ≤ w.length * (w.length * w.length) * w.length :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hQ)) hQ
    _ = _ := by ring

end PPSLattice

namespace PPSLattice

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

private def wireClock (w : Str) : Str := squareClock (squareClock (true :: w))

@[fun_prop] private theorem poly_wireClock : Poly wireClock := by
  unfold wireClock
  fun_prop

@[simp] private theorem wireClock_length (w : Str) : (wireClock w).length = (w.length+1)^4 := by
  simp [wireClock]
  ring

private def boundedUnary (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]

@[fun_prop] private theorem poly_boundedUnary : Poly (fun x : Str × ℕ => boundedUnary x.1 x.2) := by
  unfold boundedUnary
  fun_prop

private def boundedGate (clock : Str) (ell : ℕ) : Str :=
  BeyondDS.tup [boundedUnary clock ell, boundedUnary clock ell]

@[fun_prop] private theorem poly_boundedGate : Poly (fun x : Str × ℕ => boundedGate x.1 x.2) := by
  unfold boundedGate
  fun_prop

private def boundedOuts (clock : Str) (ell : ℕ) (bits : Str) : List Str :=
  bits.map fun bit => boundedUnary clock (if bit then ell else ell+1)

@[fun_prop] private theorem poly_boundedOuts :
    Poly (fun x : Str × ℕ × Str => boundedOuts x.1 x.2.1 x.2.2) := by
  unfold boundedOuts
  refine Poly.list_map (as := fun x : Str × ℕ × Str => x.2.2) ?_ ?_
  · fun_prop
  · exact Poly.comp Poly.snd Poly.snd

/-- Serialize a constant-output circuit using a clock for writing unary wire indices. -/
def constantCircuitCodeWithClock (w : Str) (ell : ℕ) (bits : Str) : Str :=
  let clock := wireClock w
  let gate := boundedGate clock ell
  BeyondDS.tup [BeyondDS.tup [gate, gate], BeyondDS.tup (boundedOuts clock ell bits)]

@[fun_prop] theorem poly_constantCircuitCodeWithClock :
    Poly (fun x : Str × ℕ × Str => constantCircuitCodeWithClock x.1 x.2.1 x.2.2) := by
  unfold constantCircuitCodeWithClock
  fun_prop

theorem constantCircuitCodeWithClock_eq (w : Str) (ell : ℕ) (bits : Str) (he : ell ≤ w.length^4) :
    constantCircuitCodeWithClock w ell bits = (constCircuit ell bits).code := by
  have hstrict : w.length^4 < (w.length+1)^4 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have hbound : ell + 1 ≤ (wireClock w).length := by rw [wireClock_length]; omega
  have hu : boundedUnary (wireClock w) ell = encNat ell := by
    rw [boundedUnary, boundedReplicate_of_le _ _ _ (by omega)]
    rfl
  have hs : boundedUnary (wireClock w) (ell+1) = encNat (ell+1) := by
    rw [boundedUnary, boundedReplicate_of_le _ _ _ hbound]
    rfl
  have ho : (bits.map fun b => boundedUnary (wireClock w) (if b then ell else ell+1)) =
      bits.map (encNat ∘ fun b => if b then ell else ell+1) := by
    apply congrArg (fun f => bits.map f)
    funext b
    cases b <;> simp [hu, hs]
  unfold constantCircuitCodeWithClock boundedGate boundedOuts constCircuit RestrictedDec.Circuit.code
  simp only [List.map_cons, List.map_nil, List.map_map, hu, ho]

end PPSLattice

namespace PPSLattice

private theorem add_bits_length_le (a b : ℕ) :
    (a + b).bits.length ≤ max a.bits.length b.bits.length + 1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  let k := max a.size b.size
  have ha : a < 2 ^ k :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ k :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change a + b < 2 ^ (k + 1)
  rw [pow_succ]
  omega

/-- Summing a binary-encoded list of natural numbers has a uniform
polynomial-time Boolean-stack implementation. -/
theorem poly_nat_sum : Poly (List.sum : List ℕ → ℕ) := by
  let F := PolyProgram.natAdd.listFoldLinear 0 1 (fun b a => by
    change (b + a).bits.length ≤ b.bits.length + 1 * (2 * a.bits.length + 1)
    have h := add_bits_length_le b a
    omega)
  let Z : PolyProgram (encodeList Nat.bits) Nat.bits (fun _ : List ℕ => 0) :=
    PolyProgram.constant (encodeList Nat.bits) Nat.bits 0
  let I := PolyProgram.identity (encodeList Nat.bits)
  exact ⟨((I.fanout Z).comp F).congr _ (fun _ => List.sum_eq_foldl_nat.symm)⟩

end PPSLattice

namespace PPSLattice

private def scalar (w : Str) (q j : ℕ) : ℕ :=
  let wd := Nat.clog 2 q
  decBin ((w.drop (j*wd)).take wd) % q

@[fun_prop] private theorem poly_scalar : Poly (fun x : Str × ℕ × ℕ => scalar x.1 x.2.1 x.2.2) := by
  unfold scalar
  dsimp only
  refine Poly.comp poly_nat_mod (Poly.pair ?_ ?_)
  · refine Poly.comp poly_decBin (Poly.comp poly_take (Poly.pair ?_ ?_))
    · refine Poly.comp poly_drop (Poly.pair Poly.fst ?_)
      fun_prop
    · exact Poly.comp poly_clog_two (Poly.comp Poly.fst Poly.snd)
  · exact Poly.comp Poly.fst Poly.snd

private theorem scalar_eq_cast (w : Str) (q k : ℕ) (j : Fin k) :
    ((scalar w q j.val : ℕ) : ZMod q) = decVec q (Nat.clog 2 q) k w j := by
  simp [scalar, decVec, ZMod.natCast_mod]

private theorem scalar_eq_val (w : Str) (q k : ℕ) (j : Fin k) :
    scalar w q j.val = (decVec q (Nat.clog 2 q) k w j).val := by
  simp [scalar, decVec, ZMod.val_natCast]

private theorem scalar_matrix_eq (w : Str) (q n k : ℕ) (t : Fin n) (j : Fin k) :
    ((scalar w q (t.val*k+j.val) : ℕ) : ZMod q) = decMat q n k w t j := by
  change _ = decVec q (Nat.clog 2 q) (n*k) w (finProdFinEquiv (t,j))
  rw [← scalar_eq_cast]
  change (scalar w q (t.val*k+j.val) : ZMod q) = (scalar w q (j.val+k*t.val) : ZMod q)
  rw [Nat.mul_comm t.val k, Nat.add_comm]

private def boundedPow2 (clock : Str) (n : ℕ) : ℕ :=
  decBin (boundedReplicate clock n false ++ [true])

@[fun_prop] private theorem poly_boundedPow2 : Poly (fun x : Str × ℕ => boundedPow2 x.1 x.2) := by
  unfold boundedPow2
  fun_prop

private theorem boundedPow2_eq (clock : Str) (n : ℕ) (hn : n ≤ clock.length) :
    boundedPow2 clock n = 2^n := by
  rw [boundedPow2, boundedReplicate_of_le _ _ _ hn]
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    change Nat.bit false (decBin (List.replicate n false ++ [true])) = _
    rw [ih (Nat.le_of_succ_le hn), Nat.bit_val, pow_succ, Nat.mul_comm]
    rfl

private def kroneckerEntry (clock : Str) (q n i t j : ℕ) : ℕ :=
  let wd := Nat.clog 2 q
  let m := n*wd
  let col := j%m
  if (i-1).testBit (j/m) then
    if col / wd = t then boundedPow2 clock (col%wd) else 0
  else 0

@[fun_prop] private theorem poly_kroneckerEntry :
    Poly (fun x : Str × ℕ × ℕ × ℕ × ℕ × ℕ =>
      kroneckerEntry x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold kroneckerEntry
  fun_prop

private theorem getD_fixedBits (z wd j : ℕ) (hj : j < wd) :
    (AvoidPlast.fixedBits wd z).getD j false = z.testBit j := by
  simp [AvoidPlast.fixedBits, List.getD_eq_getElem?_getD, List.getElem?_range hj]

private theorem kroneckerEntry_eq (clock : Str) (q n N i : ℕ)
    (t : Fin n) (j : Fin (Nat.clog 2 N * (n*Nat.clog 2 q))) (hwd : Nat.clog 2 q ≤ clock.length) :
    ((kroneckerEntry clock q n i t.val j.val : ℕ) : ZMod q) =
      kronG q n (n*Nat.clog 2 q) (Nat.clog 2 N) (encvec N i) t j := by
  let wd := Nat.clog 2 q
  let m := n*wd
  change _ = (if (encvec N i).getD (j.val / m) false then 1 else 0) *
    gadget q n (n*Nat.clog 2 q) t (Fin.modNat j)
  have hb : j.val / m < Nat.clog 2 N := (finProdFinEquiv.symm j).1.isLt
  rw [encvec, getD_fixedBits _ _ _ hb]
  change ((if (i-1).testBit (j.val/m) then
      (if j.val%m / wd = t.val then boundedPow2 clock (j.val%m % wd) else 0) else 0 : ℕ) : ZMod q) =
    (if (i-1).testBit (j.val/m) then 1 else 0) *
      (if j.val%m < wd*n ∧ j.val%m / wd = t.val then (2 : ZMod q) ^ (j.val%m % wd) else 0)
  by_cases hi : (i-1).testBit (j.val/m) = true
  · rw [if_pos hi, if_pos hi, one_mul]
    have hm := (finProdFinEquiv.symm j).2.isLt
    change j.val % m < m at hm
    have hcol : j.val % m < wd*n := by simpa [m, Nat.mul_comm] using hm
    have hp : j.val%m % wd ≤ clock.length := by
      have hpos : 0 < wd := by
        by_contra! hh
        have hz : wd = 0 := Nat.eq_zero_of_le_zero hh
        simp [m, hz] at hm
      exact (Nat.mod_lt _ hpos).le.trans hwd
    rw [boundedPow2_eq _ _ hp]
    by_cases hrow : j.val%m / wd = t.val <;> simp [hcol, hrow, Nat.cast_pow]
  · rw [if_neg hi, if_neg hi]
    simp

private def modMinus (q x y : ℕ) : ℕ := (x%q+q-y%q)%q

@[fun_prop] private theorem poly_modMinus : Poly (fun x : ℕ × ℕ × ℕ => modMinus x.1 x.2.1 x.2.2) := by
  unfold modMinus
  fun_prop

private theorem modMinus_cast {q : ℕ} (hq : 0 < q) (x y : ℕ) :
    ((modMinus q x y : ℕ) : ZMod q) = (x : ZMod q) - (y : ZMod q) := by
  have hle := (Nat.mod_lt y hq).le.trans (Nat.le_add_left q (x%q))
  rw [modMinus, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero, ZMod.natCast_mod]

abbrev DotArgs := Str × ℕ × ℕ × ℕ × Str × Str × Str × ℕ

private def dotTerm (x : DotArgs) (j t : ℕ) : ℕ :=
  let (clock, N, n, q, A, s, _, i) := x
  let colCount := Nat.clog 2 N * (n*Nat.clog 2 q)
  scalar s q t * modMinus q (scalar A q (t*colCount+j)) (kroneckerEntry clock q n i t j)

@[fun_prop] private theorem poly_dotTerm : Poly (fun x : DotArgs × ℕ × ℕ => dotTerm x.1 x.2.1 x.2.2) := by
  unfold dotTerm
  dsimp only
  fun_prop

/-- The residue of the static vector entry, using direct binary column arithmetic. -/
def staticResidue (x : DotArgs) (j : ℕ) : ℕ :=
  let (clock, _, n, q, _, _, e, _) := x
  (((boundedRange clock n).map (dotTerm x j)).sum + scalar e q j) % q

@[fun_prop] theorem poly_staticResidue : Poly (fun x : DotArgs × ℕ => staticResidue x.1 x.2) := by
  unfold staticResidue
  dsimp only
  have hm : Poly (fun x : DotArgs × ℕ => (boundedRange x.1.1 x.1.2.2.1).map
      (dotTerm x.1 x.2)) := by
    refine Poly.list_map (as := fun x : DotArgs × ℕ => boundedRange x.1.1 x.1.2.2.1)
      (f := fun x t => dotTerm x.1 x.2 t) ?_ ?_ <;> fun_prop
  have hsum := Poly.comp poly_nat_sum hm
  fun_prop

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun t : Fin n => f t.val) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp

/-- The binary arithmetic program gives the exact residue of the static dot product. -/
theorem staticResidue_eq (clock : Str) (N n q : ℕ) (A s e : Str) (i : ℕ)
    (hn : n ≤ clock.length) (hqwd : Nat.clog 2 q ≤ clock.length)
    (j : Fin (Nat.clog 2 N * (n*Nat.clog 2 q))) :
    staticResidue (clock,N,n,q,A,s,e,i) j.val =
      ((∑ t : Fin n, decVec q (Nat.clog 2 q) n s t *
        (decMat q n (Nat.clog 2 N * (n*Nat.clog 2 q)) A -
          kronG q n (n*Nat.clog 2 q) (Nat.clog 2 N) (encvec N i)) t j) +
        decVec q (Nat.clog 2 q) (Nat.clog 2 N * (n*Nat.clog 2 q)) e j).val := by
  have hq : 0 < q := by
    by_contra! h
    have he : q = 0 := Nat.eq_zero_of_le_zero h
    have hj := j.isLt
    simp [he] at hj
  change (((boundedRange clock n).map (dotTerm (clock,N,n,q,A,s,e,i) j.val)).sum +
    scalar e q j.val) % q = _
  rw [boundedRange_of_le clock n hn, map_range_eq_ofFn, ← ZMod.val_natCast]
  apply congrArg ZMod.val
  rw [Nat.cast_add, scalar_eq_cast, Fin.sum_ofFn, Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  change ((scalar s q t.val * modMinus q (scalar A q (t.val * (Nat.clog 2 N * (n*Nat.clog 2 q)) + j.val))
    (kroneckerEntry clock q n i t.val j.val) : ℕ) : ZMod q) = _
  rw [Nat.cast_mul, scalar_eq_cast, modMinus_cast hq, scalar_matrix_eq, kroneckerEntry_eq _ _ _ _ _ _ _ hqwd]
  rfl

private def columnCount (N n q : ℕ) : ℕ := Nat.clog 2 N * (n*Nat.clog 2 q)

@[fun_prop] private theorem poly_columnCount :
    Poly (fun x : ℕ × ℕ × ℕ => columnCount x.1 x.2.1 x.2.2) := by
  unfold columnCount
  fun_prop

private def boundedEncodeResidue (clock : Str) (lam q value coin : ℕ) : Str :=
  boundedFixedBits (clock++clock) (Nat.clog 2 q+lam) (value+q*coin)

@[fun_prop] private theorem poly_boundedEncodeResidue :
    Poly (fun x : Str × ℕ × ℕ × ℕ × ℕ => boundedEncodeResidue x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold boundedEncodeResidue
  fun_prop

abbrev PrefixArgs := DotArgs × ℕ × Str × List ℕ

private def boundedEncodeC (x : PrefixArgs) (j : ℕ) : Str :=
  boundedEncodeResidue x.1.1 x.2.1 x.1.2.2.2.1 (staticResidue x.1 j) (x.2.2.2.getD j 0)

private def boundedEncodeP (x : PrefixArgs) (j : ℕ) : Str :=
  let clock := x.1.1
  let q := x.1.2.2.2.1
  let lam := x.2.1
  let k := columnCount x.1.2.1 x.1.2.2.1 q
  boundedEncodeResidue clock lam q (scalar x.2.2.1 q j) (x.2.2.2.getD (k+j) 0)

@[fun_prop] private theorem poly_boundedEncodeC :
    Poly (fun x : PrefixArgs × ℕ => boundedEncodeC x.1 x.2) := by
  unfold boundedEncodeC
  fun_prop

@[fun_prop] private theorem poly_boundedEncodeP :
    Poly (fun x : PrefixArgs × ℕ => boundedEncodeP x.1 x.2) := by
  unfold boundedEncodeP
  dsimp only
  fun_prop

/-- The static prefix computed by binary arithmetic with explicit bounded loop clocks. -/
def figStaticPrefixClocked (x : PrefixArgs) : Str :=
  let (dot, lam, _, _) := x
  let (clock, N, n, q, _) := dot
  let c := boundedRange (cubeClock clock) (columnCount N n q)
  let p := boundedRange (squareClock clock) (n*lam)
  c.flatMap (boundedEncodeC x) ++ p.flatMap (boundedEncodeP x)

@[fun_prop] theorem poly_figStaticPrefixClocked : Poly figStaticPrefixClocked := by
  unfold figStaticPrefixClocked
  dsimp only
  have hc : Poly (fun x : PrefixArgs => (boundedRange (cubeClock x.1.1)
      (columnCount x.1.2.1 x.1.2.2.1 x.1.2.2.2.1)).flatMap (boundedEncodeC x)) :=
    Poly.list_flatMap poly_boundedEncodeC (by fun_prop)
  have hp : Poly (fun x : PrefixArgs => (boundedRange (squareClock x.1.1)
      (x.1.2.2.1*x.2.1)).flatMap (boundedEncodeP x)) :=
    Poly.list_flatMap poly_boundedEncodeP (by fun_prop)
  exact Poly.comp Poly.list_append (Poly.pair hc hp)

private theorem flatMap_range_encElems {q lam k : ℕ} (base : ℕ) (r : List ℕ)
    (f : ℕ → Str) (g : Fin k → ZMod q)
    (he : ∀ j : Fin k, f j.val = AvoidPlast.fixedBits (Nat.clog 2 q + lam) ((g j).val + q * r.getD (base+j.val) 0)) :
    (List.range k).flatMap f = encElems q lam base r (List.ofFn g) := by
  have hflat (xs : List ℕ) : xs.flatMap f = (xs.map f).flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  rw [hflat, map_range_eq_ofFn, encElems]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simpa using he ⟨j, by simpa using hj⟩

private theorem encElems_add (q lam : ℕ) (r : List ℕ) (xs ys : List (ZMod q)) :
    encElems q lam 0 r (xs ++ ys) = encElems q lam 0 r xs ++ encElems q lam xs.length r ys := by
  unfold encElems
  rw [List.mapIdx_append, List.flatten_append]
  congr 1
  simp only [Nat.add_zero, Nat.add_comm]

theorem figStaticPrefixClocked_eq (clock : Str) (lam N n q : ℕ) (A s e P : Str) (i : ℕ) (r : List ℕ)
    (hlam : lam ≤ clock.length) (hN : Nat.clog 2 N ≤ clock.length) (hn : n ≤ clock.length)
    (hq : Nat.clog 2 q ≤ clock.length) :
    figStaticPrefixClocked ((clock,N,n,q,A,s,e,i),lam,P,r) =
      figStaticPrefixFromFields lam N n q A s e P i r := by
  have hc : columnCount N n q ≤ (cubeClock clock).length := by
    rw [length_cubeClock]
    calc
      _ ≤ clock.length * (clock.length * clock.length) := Nat.mul_le_mul hN (Nat.mul_le_mul hn hq)
      _ = _ := by ring
  have hp : n*lam ≤ (squareClock clock).length := by
    rw [length_squareClock]
    exact Nat.mul_le_mul hn hlam
  have hb : Nat.clog 2 q + lam ≤ (clock++clock).length := by
    rw [List.length_append]
    exact Nat.add_le_add hq hlam
  unfold figStaticPrefixClocked figStaticPrefixFromFields figPreOut
  dsimp only
  rw [encElems_add, boundedRange_of_le _ _ hc, boundedRange_of_le _ _ hp, List.length_ofFn]
  congr 1
  · apply flatMap_range_encElems
    intro j
    rw [boundedEncodeC, boundedEncodeResidue, boundedFixedBits_of_le _ _ _ hb,
      staticResidue_eq _ _ _ _ _ _ _ _ hn hq j]
    simp only [Nat.zero_add]
  · apply flatMap_range_encElems
    intro j
    rw [boundedEncodeP]
    dsimp only
    rw [boundedEncodeResidue, boundedFixedBits_of_le _ _ _ hb, scalar_eq_val P q (n*lam) j]
    congr 2
    change (decVec q (Nat.clog 2 q) (n*lam) P j).val =
      (decVec q (Nat.clog 2 q) (n*lam) P (finProdFinEquiv (finProdFinEquiv.symm j))).val
    rw [Equiv.apply_symm_apply]

end PPSLattice

namespace PPSLattice

private def staticPrefixArgs (w : Str) : PrefixArgs :=
  let fields := BeyondDS.untup w
  ((w, decBin (fields.getD 1 []), BeyondDS.decNat (fields.getD 2 []), decBin (fields.getD 3 []),
    fields.getD 4 [], fields.getD 5 [], fields.getD 6 [], decBin (fields.getD 10 [])),
    BeyondDS.decNat (fields.getD 0 []), fields.getD 7 [],
    (BeyondDS.untup (fields.getD 12 [])).map decBin)

private theorem poly_field (j : ℕ) : Poly (fun w : Str => (BeyondDS.untup w).getD j []) :=
  Poly.comp (poly_getD []) (Poly.pair poly_untup (OAI.MetricKMedian.Binary.Automatic.Poly.const j))

@[fun_prop] private theorem poly_staticPrefixArgs : Poly staticPrefixArgs := by
  unfold staticPrefixArgs
  dsimp only
  have hNat (j : ℕ) := Poly.comp BeyondDS.poly_decNat (poly_field j)
  have hBin (j : ℕ) := Poly.comp poly_decBin (poly_field j)
  have hcoins : Poly (fun w : Str => (BeyondDS.untup ((BeyondDS.untup w).getD 12 [])).map decBin) :=
    Poly.list_map (f := fun (_ : Str) x => decBin x) (Poly.comp poly_decBin Poly.snd)
      (Poly.comp poly_untup (poly_field 12))
  exact Poly.pair (Poly.pair Poly.identity (Poly.pair (hBin 1) (Poly.pair (hNat 2)
    (Poly.pair (hBin 3) (Poly.pair (poly_field 4) (Poly.pair (poly_field 5)
      (Poly.pair (poly_field 6) (hBin 10))))))))
    (Poly.pair (hNat 0) (Poly.pair (poly_field 7) hcoins))

@[fun_prop] private theorem poly_figInputLen : Poly figInputLen := by
  unfold figInputLen
  dsimp only
  have hn : Poly (fun w : Str => BeyondDS.decNat ((BeyondDS.untup w).getD 2 [])) :=
    Poly.comp BeyondDS.poly_decNat (Poly.comp (poly_getD []) (Poly.pair poly_untup (OAI.MetricKMedian.Binary.Automatic.Poly.const 2)))
  have hq : Poly (fun w : Str => decBin ((BeyondDS.untup w).getD 3 [])) :=
    Poly.comp poly_decBin (Poly.comp (poly_getD []) (Poly.pair poly_untup (OAI.MetricKMedian.Binary.Automatic.Poly.const 3)))
  have hw := Poly.comp poly_clog_two hq
  exact Poly.comp Poly.nat_mul (Poly.pair (Poly.comp Poly.nat_mul (Poly.pair hn
    (Poly.comp Poly.nat_mul (Poly.pair hn hw)))) hw)

private theorem staticPrefixArgs_correct (w : Str) :
    figStaticPrefixClocked (staticPrefixArgs w) = figStaticPrefixFromCode w := by
  unfold staticPrefixArgs figStaticPrefixFromCode
  dsimp only
  apply figStaticPrefixClocked_eq
  · exact (BeyondDS.decNat_le_length _).trans (BeyondDS.untup_field_length_le w 0)
  · exact (clog_decBin_le_length _).trans (BeyondDS.untup_field_length_le w 1)
  · exact (BeyondDS.decNat_le_length _).trans (BeyondDS.untup_field_length_le w 2)
  · exact (clog_decBin_le_length _).trans (BeyondDS.untup_field_length_le w 3)

private theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

/-- Figure 1's exact total static gate code has a polynomial-time multi-stack machine. -/
theorem fig_static_circuit_code_polytime :
    PolyTimeComputable (fun w => (figStaticCircuit w).code) := by
  let f (w : Str) : Str := constantCircuitCodeWithClock w (figInputLen w)
    (figStaticPrefixClocked (staticPrefixArgs w))
  have hprefix : Poly (fun w : Str => figStaticPrefixClocked (staticPrefixArgs w)) :=
    Poly.comp (f := figStaticPrefixClocked) (g := staticPrefixArgs)
      poly_figStaticPrefixClocked poly_staticPrefixArgs
  have hargs : Poly (fun w : Str => (w, figInputLen w, figStaticPrefixClocked (staticPrefixArgs w))) :=
    Poly.pair (Poly.identity (α := Str)) (Poly.pair poly_figInputLen hprefix)
  have hp : Poly f :=
    Poly.comp (f := fun x : Str × ℕ × Str => constantCircuitCodeWithClock x.1 x.2.1 x.2.2)
      (g := fun w : Str => (w, figInputLen w, figStaticPrefixClocked (staticPrefixArgs w)))
      poly_constantCircuitCodeWithClock hargs
  have he (w : Str) : f w = (figStaticCircuit w).code := by
    change constantCircuitCodeWithClock w (figInputLen w) (figStaticPrefixClocked (staticPrefixArgs w)) = _
    exact (congrArg (constantCircuitCodeWithClock w (figInputLen w)) (staticPrefixArgs_correct w)).trans
      (constantCircuitCodeWithClock_eq w _ _ (figInputLen_le_length_pow w))
  exact (funext he) ▸ raw_of_poly hp

end PPSLattice

theorem solution :
    PolyTimeComputable (fun w => (PPSLattice.figStaticCircuit w).code) :=
  PPSLattice.fig_static_circuit_code_polytime
