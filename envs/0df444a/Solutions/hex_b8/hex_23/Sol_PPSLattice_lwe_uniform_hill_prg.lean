-- Prove2me | solution 1 for PPSLattice.lwe_uniform_hill_prg
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:56:03.576434+00:00
-- url     : https://prove2.me/submissions/37e2b2d9-18b5-4ef7-bfe8-8e7ff49f4f15

import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_e0.hex_9c.Def_PPSLattice_OWFExists
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Definitions.hex_0c.hex_a9.Def_PPSLattice_gadget
import Definitions.hex_92.hex_9f.Def_PPSLattice_gadgetInv
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow

set_option autoImplicit false
set_option maxHeartbeats 4500000
open Polynomial QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPSLattice

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] private theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] private theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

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
private noncomputable def program : PolyProgram id (encodeList id) untup :=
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
private noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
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
private noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
private noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
private noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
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

private noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] private theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace BeyondDS

private theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

@[fun_prop] private theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] private theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] private theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] private theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] private theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
private def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

private theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] private theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

namespace NativeTupleMachines

private def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] private theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] private theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

private theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

end NativeTupleMachines
end PPSLattice

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
private theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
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
private theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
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
private theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
private theorem map_prefix (a b : ℕ) :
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

private theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

private theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

/-- A uniform sampler may reserve a polynomial upper bound on its fair-coin budget, provided
its native program uses only the stated number of coins on each coded input. -/
private theorem PPTSampler.of_native_prefix {ι : Type} (code : ι → Str) (need : ι → ℕ) (law : ι → PMF Str)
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

/-- A fixed polynomial with natural coefficients is a polynomial-time binary operation. -/
private theorem poly_eval_fixed (p : ℕ[X]) : Poly (fun n : ℕ => p.eval n) := by
  have hpow (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (α := ℕ) (1 : ℕ))
    | succ k ih =>
      simp only [pow_succ]
      exact Poly.comp (show Poly (fun x : ℕ × ℕ => x.1 * x.2) from ⟨PolyProgram.natMul⟩)
        (Poly.pair ih Poly.identity)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (show Poly (fun x : ℕ × ℕ => x.1 + x.2) from ⟨PolyProgram.natAdd⟩)
      (Poly.pair hp hq)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    change Poly (fun n : ℕ => a * n ^ k)
    exact Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) ⟨PolyProgram.natMul⟩
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const a) (hpow k))

private theorem natPolynomial_eval_mono (p : ℕ[X]) {n m : ℕ} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end PPSLattice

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

end PPSLattice

namespace PPSLattice

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

end PPSLattice

namespace HILLPowerBounds

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm

end HILLPowerBounds

namespace PPSLattice.GarbRows
abbrev Label (n : ℕ) := Fin n → Bool
private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

end PPSLattice.GarbRows

section

open QAlgorithms.Complexity 

namespace PPSLattice.HILLBridge

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

theorem size_le_budget (B : ℕ) : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Keeping the prefix of a uniformly random word gives the uniform law of the shorter
length, including an empty prefix. -/
theorem uniformDist_take {B k : ℕ} (h : k ≤ B) :
    (AvgPHETH.uniformDist B).map (List.take k) = AvgPHETH.uniformDist k := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have hf : List.take k ∘ (List.ofFn : (Fin B → Bool) → Str) =
      List.ofFn ∘ (fun (r : Fin B → Bool) (i : Fin k) => r (Fin.castLE h i)) := by
    funext r
    exact UniformCoins.ofFn_take_prefix h r
  rw [hf,← PMF.map_comp,UniformCoins.map_prefix_of_le h]

end PPSLattice.HILLBridge

end

section

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.HILLBridge

private theorem decBin_bound (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    change Nat.bit b (decBin bs) < 2^(bs.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem fixedBits_as_ofFn (k d : ℕ) :
    List.ofFn (fun i : Fin d => k.testBit i.val) = AvoidPlast.fixedBits d k := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

/-- Fixed-width little-endian decoding indexes exactly the fair coin sample space. -/
noncomputable def bitsIndex (d : ℕ) : (Fin d → Bool) ≃ Fin (2^d) := by
  let f : (Fin d → Bool) → Fin (2^d) := fun r =>
    ⟨decBin (List.ofFn r), by simpa using decBin_bound (List.ofFn r)⟩
  have hs : Function.Surjective f := by
    intro k
    refine ⟨fun i => k.val.testBit i.val,?_⟩
    apply Fin.ext
    exact (congrArg decBin (fixedBits_as_ofFn k.val d)).trans (decBin_fixedBits_of_lt d k.val k.isLt)
  apply Equiv.ofBijective f
  exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs,by simp⟩

theorem bitsIndex_value (d : ℕ) (r : Fin d → Bool) :
    (bitsIndex d r).val = decBin (List.ofFn r) := rfl

theorem uniform_decBin (d : ℕ) :
    (AvgPHETH.uniformDist d).map decBin = (PMF.uniformOfFintype (Fin (2^d))).map Fin.val := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have he : decBin ∘ List.ofFn = Fin.val ∘ bitsIndex d := by
    funext r
    exact (bitsIndex_value d r).symm
  rw [he,← PMF.map_comp,UniformCoins.map_equiv]

end PPSLattice.HILLBridge

end

section

open QAlgorithms.Complexity HILL.PRG

namespace PPSLattice.HILLBridge

theorem header_split (n : ℕ) (x : Str) : encAdvice n 0 x = encAdvice n 0 [] ++ x := by
  simp [encAdvice,HILL.PRG.enc,List.append_assoc]

theorem header_length (n : ℕ) : (encAdvice n 0 []).length = n+2 := by
  simp [encAdvice,HILL.PRG.enc]

theorem header_decNat (n : ℕ) (x : Str) : BeyondDS.decNat (encAdvice n 0 x) = n := by
  unfold encAdvice HILL.PRG.enc
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,BeyondDS.decNat]
    exact congrArg (·+1) ih

theorem cube_of_length (n : ℕ) (w : Str) (hw : w.length = n) : w ∈ Levin2003.cube n := by
  have hc : w ∈ Levin2003.cube w.length :=
    Finset.mem_image.mpr ⟨fun i : Fin w.length => w[i.val],Finset.mem_univ _,List.ofFn_getElem⟩
  rwa [hw] at hc

theorem length_of_cube (n : ℕ) (w : Str) (hw : w ∈ Levin2003.cube n) :
    w.length = n := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
  simp

end PPSLattice.HILLBridge

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

theorem uniformMat_is_uniform (q n m : ℕ) [NeZero q] :
    uniformMat q n m = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  unfold uniformMat
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv Matrix.of

/-- Both LWE worlds have the independent uniform public-matrix marginal. -/
theorem lweSample_matrix_marginal (q n m : ℕ) (χ : ℝ) (real : Bool) :
    (lweSample q n m χ real).map Prod.fst = uniformMat q n m := by
  unfold lweSample
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rw [show (fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
      (if real then
        (iidVec (uniformZq q) n).bind (fun s =>
          (iidVec (dGaussZq q χ) m).map (fun e j => (∑ i, s i * A i j) + e j))
        else iidVec (uniformZq q) m).map (fun _ => A)) = PMF.pure by
    funext A
    exact PMF.map_const _ A]
  exact PMF.bind_pure _

/-- The image event for a deterministic $k$-coin sampler has probability
one under the sampler and probability at most $2^k/q^{nm}$ under the LWE
public-matrix marginal, in either world. -/
theorem lwe_public_matrix_coin_bound (q n m k : ℕ) [NeZero q]
    (χ : ℝ) (real : Bool) (f : (Fin k → Bool) → Matrix (Fin n) (Fin m) (ZMod q)) :
    ((PMF.uniformOfFintype (Fin k → Bool)).map f).toOuterMeasure (Set.range f) = 1 ∧
      ((lweSample q n m χ real).map Prod.fst).toOuterMeasure (Set.range f) ≤
        (2 ^ k : ℝ≥0∞) / (q : ℝ≥0∞) ^ (n*m) := by
  classical
  constructor
  · apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    rw [PMF.support_map]
    exact Set.image_subset_range _ _
  · rw [lweSample_matrix_marginal, uniformMat_is_uniform]
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]
    have hMat :
        Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) = q^(n*m) := by
      rw [← Fintype.card_congr Matrix.of]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, Nat.mul_comm]
    rw [hMat, Nat.cast_pow]
    apply ENNReal.div_le_div_right
    have h := Fintype.card_range_le f
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl

private theorem pmf_bind_congr_support {α β : Type}
    (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- Split a tape into fixed-size blocks and run one deterministic sampler on
each block, in increasing block order. -/
def sampleFairChunks {α : Type} (g : Str → α) (k : ℕ) : (m : ℕ) → Str → (Fin m → α)
  | 0, _ => Fin.elim0
  | m+1, bits => Fin.cons (g (bits.take k)) (sampleFairChunks g k m (bits.drop k))

/-- A single tape of k*m fair bits provides exactly m independent k-bit
inputs to the deterministic sampler. -/
theorem sampleFairChunks_law {α : Type} (g : Str → α) (k m : ℕ) :
    (AvgPHETH.uniformDist (k*m)).map (sampleFairChunks g k m) =
      iidVec ((AvgPHETH.uniformDist k).map g) m := by
  induction m with
  | zero => simp [sampleFairChunks,iidVec,uniformDist_zero,PMF.pure_map]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*m) k, ← uniformDist_append, PMF.map_bind, iidVec, PMF.bind_map]
    apply pmf_bind_congr_support
    intro a ha
    have hlen := uniformDist_support_length k ha
    rw [PMF.map_comp, ← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext b
    change Fin.cons (α:=fun _ : Fin (m+1) => α) (g ((a++b).take k))
      (sampleFairChunks g k m ((a++b).drop k)) =
      Fin.cons (α:=fun _ : Fin (m+1) => α) (g a) (sampleFairChunks g k m b)
    rw [List.take_left' hlen, List.drop_left' hlen]

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- The exact rational Taylor approximation of the exponential. -/
def rationalTaylor (x : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, x^i / (i.factorial : ℚ)

private theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (n+1).factorial * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ (n+1).factorial * (n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

private theorem rationalTaylor_error (x : ℚ) (r : ℕ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp (x : ℝ) - (rationalTaylor x (r+2) : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let n := r+2
  have hn : 0 < n := by omega
  have h2 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hmain := Real.exp_bound hx hn
  have hcast : (rationalTaylor x n : ℝ) =
      ∑ i ∈ Finset.range n, (x : ℝ)^i / (i.factorial : ℝ) := by
    unfold rationalTaylor
    push_cast
    rfl
  rw [hcast]
  refine hmain.trans ?_
  have hb : (↑(n+1) : ℝ) / ((n.factorial : ℝ)*n) ≤ 2 / (n.factorial : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hfac).mpr
    have hn' := mul_le_mul_of_nonneg_right (show (n : ℝ)+1 ≤ 2*n by linarith) hfac.le
    push_cast
    linarith [hn', show 2 * ((n.factorial : ℝ) * n) = (2*n)*(n.factorial : ℝ) by ring]
  have hfac2 : (2 : ℝ)^(r+1) ≤ (n.factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_succ (r+1)
  calc
    _ ≤ ((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ)*n) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
    _ ≤ 2 / (n.factorial : ℝ) := hb
    _ ≤ 2 / (2 : ℝ)^(r+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hfac2
    _ = ((2 : ℝ)⁻¹)^r := by
      rw [pow_succ, inv_pow]
      field_simp

def ratClamp (x : ℚ) : ℚ := max 0 (min 1 x)

private theorem ratClamp_cast (x : ℚ) :
    (ratClamp x : ℝ) = max 0 (min 1 (x : ℝ)) := by
  have hc : Monotone (fun y : ℚ => (y : ℝ)) := fun a b h => by change (a : ℝ) ≤ (b : ℝ); exact_mod_cast h
  simp [ratClamp, hc.map_max, hc.map_min]

private theorem clamp_distance {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u - max 0 (min 1 v)| ≤ |u - v| := by
  by_cases h0 : v < 0
  · have h1 : v ≤ 1 := by linarith
    simp only [min_eq_right h1, max_eq_left h0.le, sub_zero,
      abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.mpr (h0.le.trans hu0))]
    linarith
  · by_cases h1 : 1 < v
    · simp only [min_eq_left h1.le, max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        abs_of_nonpos (sub_nonpos.mpr hu1), abs_of_nonpos (sub_nonpos.mpr (hu1.trans h1.le))]
      linarith
    · simp [min_eq_right (le_of_not_gt h1), max_eq_right (le_of_not_gt h0)]

/-- Evaluate a rational approximation to $\exp(-x)$ by Taylor approximation
on $[-1,0]$, clamping to $[0,1]$, and a positive integer power. The scale
$L$ is a public upper bound on $x$. -/
def rationalExpNegative (x : ℚ) (L r : ℕ) : ℚ :=
  (ratClamp (rationalTaylor (-x / (L : ℚ)) (r+L+2)))^L

theorem rationalExpNegative_unit (x : ℚ) (L r : ℕ) :
    0 ≤ rationalExpNegative x L r ∧ rationalExpNegative x L r ≤ 1 := by
  unfold rationalExpNegative
  refine ⟨pow_nonneg (le_max_left _ _) _, pow_le_one₀ (le_max_left _ _) ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

/-- The rational approximation has the requested absolute dyadic error. -/
theorem rationalExpNegative_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (rationalExpNegative x L r : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let y := -x / (L : ℚ)
  let a := Real.exp (y : ℝ)
  let b := (ratClamp (rationalTaylor y (r+L+2)) : ℝ)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hy : (y : ℝ) = -(x : ℝ)/(L : ℝ) := by simp [y]
  have hy0 : (y : ℝ) ≤ 0 := by rw [hy]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hLR.le
  have hy1 : -(1 : ℝ) ≤ (y : ℝ) := by
    rw [hy]
    apply (le_div_iff₀ hLR).mpr
    have hxLR : (x : ℝ) ≤ L := by exact_mod_cast hxL
    linarith
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr hy0
  have hbCast : b = max 0 (min 1 (rationalTaylor y (r+L+2) : ℝ)) := ratClamp_cast _
  have hb0 : 0 ≤ b := hbCast ▸ le_max_left _ _
  have hb1 : b ≤ 1 := hbCast ▸ max_le (by norm_num) (min_le_left _ _)
  have hbase : |a-b| ≤ ((2 : ℝ)⁻¹)^(r+L) := by
    rw [hbCast]
    exact (clamp_distance ha0 ha1).trans (rationalTaylor_error y (r+L) (abs_le.mpr ⟨hy1,by linarith⟩))
  have haPow : Real.exp (-(x : ℝ)) = a^L := by
    dsimp [a]
    rw [← Real.exp_nat_mul, hy]
    congr 1
    field_simp
  have hbPow : (rationalExpNegative x L r : ℝ) = b^L := by
    simp [rationalExpNegative, b, y]
  rw [haPow, hbPow]
  have hmax : max |a| |b| ≤ 1 := by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using max_le ha1 hb1
  have hmaxPow : (max |a| |b|)^(L-1) ≤ 1 := pow_le_one₀ ((abs_nonneg a).trans (le_max_left _ _)) hmax
  have hLPow : (L : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hRatio : ((2 : ℝ)⁻¹)^L*(L : ℝ) ≤ 1 := by
    rw [inv_pow, inv_mul_eq_div]
    exact (div_le_one₀ (by positivity)).mpr hLPow
  calc
    _ ≤ |a-b| * (L : ℝ) * (max |a| |b|)^(L-1) := abs_pow_sub_pow_le ..
    _ ≤ |a-b| * (L : ℝ) := mul_le_of_le_one_right (by positivity) hmaxPow
    _ ≤ ((2 : ℝ)⁻¹)^(r+L) * (L : ℝ) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = ((2 : ℝ)⁻¹)^r * (((2 : ℝ)⁻¹)^L * L) := by rw [pow_add, mul_assoc]
    _ ≤ ((2 : ℝ)⁻¹)^r := mul_le_of_le_one_right (by positivity) hRatio

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q - 1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have h := Nat.lt_size_self (q - 1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (show 1 < 2 by decide) q
      omega

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

theorem poly_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  have h : Poly (fun x : ℕ × ℕ => (x.1.bits[x.2]?).getD false) := by
    exact Poly.list_getD_comp false (Poly.comp poly_binaryDigits Poly.fst) Poly.snd
  exact ⟨h.program.congr _ (fun x => by rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl)⟩

/-- The fixed-width little-endian encoding of residues has a uniform
polynomial-time binary-machine implementation. -/
theorem poly_residueBits : Poly (fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2) := by
  let code : ℕ × ℕ → List Bool := fun x =>
    (List.range (x.1 - 1).bits.length).map (x.2.testBit)
  have h : Poly code := by
    unfold code
    have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => x.1.2.testBit x.2) :=
      Poly.comp (f := fun a : ℕ × ℕ => a.1.testBit a.2)
        (g := fun x : (ℕ × ℕ) × ℕ => (x.1.2, x.2)) poly_testBit (by fun_prop)
    have hbs : Poly (fun x : ℕ × ℕ => (x.1 - 1).bits) :=
      Poly.comp (f := Nat.bits) (g := fun x : ℕ × ℕ => x.1 - 1)
        poly_binaryDigits (by fun_prop)
    have hi : Poly (fun x : ℕ × ℕ => List.range (x.1 - 1).bits.length) :=
      Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices hbs
    exact Poly.list_map hbit hi
  exact ⟨h.program.congr _ (fun x => by simp [code, AvoidPlast.fixedBits, clog_two_eq_size_pred,
    Nat.size_eq_bits_len])⟩

theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

/-- Decoding a fixed-width bit string recovers the original number whenever
it fits in the encoded width. -/
theorem wordValue_fixedBits (w v : ℕ) (hfit : v < 2 ^ w) :
    Word.value (AvoidPlast.fixedBits w v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [wordValue_testBit]
  by_cases hi : i < w
  · simp [AvoidPlast.fixedBits, hi]
  · have hlt : v < 2 ^ i := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [AvoidPlast.fixedBits, hi, Nat.testBit_eq_false_of_lt hlt]

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Clock := List Bool

private theorem poly_rationalProd : Poly (List.prod : List ℚ → ℚ) := ⟨PolyProgram.ratProd⟩

private theorem poly_rationalSum : Poly (List.sum : List ℚ → ℚ) := ⟨PolyProgram.ratSum⟩

private theorem poly_clockTake : Poly (fun p : Clock × ℕ => p.1.take p.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_ratPowClock : Poly (fun p : ℚ × Clock => p.1 ^ p.2.length) := by
  have hMap : Poly (fun p : ℚ × Clock => p.2.map fun _ => p.1) :=
    Poly.list_map (show Poly (fun p : (ℚ × Clock) × Bool => p.1.1) by fun_prop) Poly.snd
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hMap).program.congr _ ?_⟩
  intro p
  induction p.2 with
  | nil => simp
  | cons _ bs ih => simpa [List.prod_cons, pow_succ', List.length_cons] using congrArg (p.1 * ·) ih

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem poly_ratFactorialClock : Poly (fun p : Clock => (p.length.factorial : ℚ)) := by
  have hFactors : Poly (fun p : Clock => (List.range p.length).map fun i => ((i+1 : ℕ) : ℚ)) := by
    apply Poly.list_map _ (show Poly (fun p : Clock => List.range p.length) from Poly.list_indices)
    fun_prop
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hFactors).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.prod_ofFn]
  have h := Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1 : ℕ) : ℚ)) p.length
  rw [h, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private def rationalTaylorTerm (p : (ℚ × Clock) × ℕ) : ℚ :=
  let pre :=  p.1.2.take p.2
  p.1.1 ^ pre.length / (pre.length.factorial : ℚ)

private theorem poly_rationalTaylorTerm : Poly rationalTaylorTerm := by
  have hPre : Poly (fun p : (ℚ × Clock) × ℕ => p.1.2.take p.2) :=
    Poly.comp (f := fun p : Clock × ℕ => p.1.take p.2)
      (g := fun p : (ℚ × Clock) × ℕ => (p.1.2, p.2)) poly_clockTake (by fun_prop)
  have hFact : Poly (fun p : (ℚ × Clock) × ℕ => ((p.1.2.take p.2).length.factorial : ℚ)) :=
    Poly.comp (f := fun p : Clock => (p.length.factorial : ℚ)) poly_ratFactorialClock hPre
  have hPow : Poly (fun p : (ℚ × Clock) × ℕ => p.1.1 ^ (p.1.2.take p.2).length) :=
    Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length) poly_ratPowClock
      (Poly.pair (by fun_prop) hPre)
  exact Poly.comp (f := fun p : ℚ × ℚ => p.1 / p.2) Poly.rat_div (Poly.pair hPow hFact)

private theorem poly_rationalTaylorClock : Poly (fun p : ℚ × Clock => rationalTaylor p.1 p.2.length) := by
  have hi : Poly (fun p : ℚ × Clock => List.range p.2.length) :=
    Poly.comp (f := fun p : Clock => List.range p.length) Poly.list_indices Poly.snd
  have hw : Poly (fun p : ℚ × Clock =>
      (List.range p.2.length).map (fun i => rationalTaylorTerm (p,i))) :=
    Poly.list_map poly_rationalTaylorTerm hi
  refine ⟨(Poly.comp (f := List.sum) poly_rationalSum hw).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.sum_ofFn]
  unfold rationalTaylor
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => p.1 ^ i / (i.factorial : ℚ)) p.2.length]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (p.2.take i.val).length = i.val := by
    simp
  change p.1 ^ (p.2.take i.val).length / ((p.2.take i.val).length.factorial : ℚ) = _
  rw [hi]

private theorem poly_ratClamp : Poly ratClamp := by
  unfold ratClamp
  have hlo : Poly (fun x : ℚ => min 1 x) := by
    have he : (fun x : ℚ => min 1 x) = (fun x : ℚ => if x ≤ 1 then x else 1) := by
      funext x
      by_cases h : x ≤ 1
      · simp [min_eq_right h, h]
      · simp [min_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (1 : ℚ))
  have hhi : Poly (fun x : ℚ => max 0 x) := by
    have he : (fun x : ℚ => max 0 x) = (fun x : ℚ => if 0 ≤ x then x else 0) := by
      funext x
      by_cases h : 0 ≤ x
      · simp [max_eq_right h, h]
      · simp [max_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (0 : ℚ))
  exact Poly.comp (f := fun x : ℚ => max 0 x) hhi hlo

/-- The rational approximation, with scale and precision supplied as lengths
of unary clocks, has a stock Boolean-stack polynomial-time implementation. -/
theorem rationalExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => rationalExpNegative p.1 p.2.1.length p.2.2.length) := by
  let fullClock : ℚ × Clock × Clock → Clock := fun p => p.2.2 ++ p.2.1 ++ [false,false]
  have hc : Poly fullClock := by unfold fullClock; fun_prop
  have harg : Poly (fun p : ℚ × Clock × Clock => -p.1 / (p.2.1.length : ℚ)) := by fun_prop
  have ht := Poly.comp (f := fun p : ℚ × Clock => rationalTaylor p.1 p.2.length)
    poly_rationalTaylorClock (Poly.pair harg hc)
  have hcl := Poly.comp (f := ratClamp) poly_ratClamp ht
  have hp := Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length)
    poly_ratPowClock (Poly.pair hcl (show Poly (fun p : ℚ × Clock × Clock => p.2.1) by fun_prop))
  exact ⟨hp.program.congr _ (fun p => by simp [rationalExpNegative, fullClock, Nat.add_assoc])⟩

end PPSLattice

end

section

set_option autoImplicit false

open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

namespace PPSLattice

/-- Binary modular reduction has a uniform polynomial-time implementation. -/
@[fun_prop] theorem poly_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) :=
  ⟨PolyProgram.natMod⟩

/-- Binary modular addition in the order modulus, left operand, right operand. -/
theorem poly_mod_add : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) % x.1) := by
  fun_prop

/-- Binary modular multiplication in the order modulus, left operand, right operand. -/
theorem poly_mod_mul : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 * x.2.2) % x.1) := by
  fun_prop

/-- Binary modular subtraction for residue inputs smaller than the modulus. -/
theorem poly_mod_sub : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.1 - x.2.2) % x.1) := by
  fun_prop

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private def floorMagnitude (x : ℚ) : ℕ := x.num.natAbs / x.den

private theorem poly_floorMagnitude : Poly floorMagnitude := by
  have hnum : Poly (fun x : ℚ => x.num.natAbs) :=
    ⟨PolyProgram.ratNum.comp PolyProgram.intAbs⟩
  have hden : Poly (fun x : ℚ => x.den) := ⟨PolyProgram.ratDen⟩
  exact Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2)
    ⟨PolyProgram.natDiv⟩ (Poly.pair hnum hden)

private theorem floorMagnitude_nonnegative_spec (x : ℚ) (hx : 0 ≤ x) :
    (floorMagnitude x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (floorMagnitude x : ℝ)+1 := by
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden : (0 : ℝ) < x.den := by positivity
  have heq : (x : ℝ) = (x.num.natAbs : ℝ)/(x.den : ℝ) := by
    have hq : x = (x.num.natAbs : ℚ)/(x.den : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum, Rat.num_div_den]
    have hqR := congrArg (fun y : ℚ => (y : ℝ)) hq
    push_cast at hqR
    exact hqR
  rw [heq]
  constructor
  · apply (le_div_iff₀ hden).mpr
    exact_mod_cast Nat.div_mul_le_self x.num.natAbs x.den
  · apply (div_lt_iff₀ hden).mpr
    have hl : x.num.natAbs < (x.num.natAbs / x.den + 1) * x.den := by
      exact (Nat.div_lt_iff_lt_mul (Rat.den_pos _)).1 (by omega)
    exact_mod_cast hl

private theorem poly_powTwoClock : Poly (fun xs : Clock => 2^xs.length) := by
  have hMap : Poly (fun xs : Clock => xs.map fun _ => false) := by
    apply Poly.list_map _ Poly.identity
    fun_prop
  have hAppend : Poly (fun xs : Clock => (xs.map fun _ => false) ++ [true]) :=
    Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
      (Poly.pair hMap (Automatic.Poly.const ([true] : Clock)))
  refine ⟨(Poly.comp (f := Word.value) poly_wordValue hAppend).program.congr _ ?_⟩
  intro xs
  have hz : Word.value (xs.map fun _ => false) = 0 := (Word.value_zero _).2 (by simp)
  rw [Word.value_append, hz]
  simp

/-- A nonnegative integer weight obtained by rounding the rational approximation
to $\exp(-x)$ at the requested dyadic precision. -/
def integerExpNegative (x : ℚ) (L r : ℕ) : ℕ :=
  floorMagnitude ((2 : ℚ)^r * rationalExpNegative x L r)

theorem integerExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => integerExpNegative p.1 p.2.1.length p.2.2.length) := by
  have hscaleN : Poly (fun p : ℚ × Clock × Clock => 2^p.2.2.length) :=
    Poly.comp (f := fun xs : Clock => 2^xs.length) poly_powTwoClock (by fun_prop)
  have hscale := Poly.comp (f := fun n : ℕ => (n : ℚ)) Poly.rat_ofNat hscaleN
  have ht := Poly.comp (f := fun p : ℚ × ℚ => p.1 * p.2) Poly.rat_mul
    (Poly.pair hscale rationalExpNegative_clock_poly)
  exact ⟨(Poly.comp (f := floorMagnitude) poly_floorMagnitude ht).program.congr _ (by
    intro p
    simp [integerExpNegative])⟩

theorem integerExpNegative_scaled_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤
      2 * ((2 : ℝ)⁻¹)^r := by
  let b := rationalExpNegative x L r
  have h0 := (rationalExpNegative_unit x L r).1
  have hp : 0 < (2 : ℝ)^r := by positivity
  obtain ⟨hl, hu⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r * b) (by
    exact mul_nonneg (by positivity) h0)
  change (integerExpNegative x L r : ℝ) ≤ (_ : ℚ) at hl
  change (_ : ℚ) < (integerExpNegative x L r : ℝ) + 1 at hu
  push_cast at hl hu
  have hf1 : (integerExpNegative x L r : ℝ)/(2 : ℝ)^r ≤ (b : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using hl
  have hf2 : |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤ ((2 : ℝ)⁻¹)^r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hf1), inv_pow, ← one_div]
    apply (le_div_iff₀ hp).mpr
    have h := div_mul_cancel₀ (integerExpNegative x L r : ℝ) hp.ne'
    rw [sub_mul, h]
    linarith [show (b : ℝ)*(2 : ℝ)^r < (integerExpNegative x L r : ℝ)+1 by simpa [mul_comm] using hu]
  calc
    _ ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| +
        |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| := by
      let t := (integerExpNegative x L r : ℝ)/(2 : ℝ)^r
      have ht : Real.exp (-(x : ℝ)) - t =
        (Real.exp (-(x : ℝ)) - (b : ℝ)) + ((b : ℝ) - t) := by ring
      change |Real.exp (-(x : ℝ)) - t| ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| + |(b : ℝ) - t|
      rw [ht]
      exact abs_add_le ..
    _ ≤ _ := by
      have h1 := rationalExpNegative_error x L r hL hx0 hxL
      linarith

theorem integerExpNegative_zero (L r : ℕ) :
    integerExpNegative 0 L r = 2^r := by
  have hTaylor : rationalTaylor 0 (r+L+2) = 1 := by
    unfold rationalTaylor
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num
    · intro b _ hb
      simp [zero_pow hb]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr (by omega)))
  have hRat : rationalExpNegative 0 L r = 1 := by
    simp [rationalExpNegative, hTaylor, ratClamp]
  simp [integerExpNegative, floorMagnitude, hRat, ← Nat.cast_pow]

theorem integerExpNegative_le_pow (x : ℚ) (L r : ℕ) : integerExpNegative x L r ≤ 2^r := by
  let y := rationalExpNegative x L r
  have hu := rationalExpNegative_unit x L r
  obtain ⟨hb,ht⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r*y) (by
    exact mul_nonneg (by positivity) hu.1)
  suffices hh : (integerExpNegative x L r : ℝ) ≤ (2 : ℝ)^r by exact_mod_cast hh
  calc
    _ ≤ (((2 : ℚ)^r*y : ℚ) : ℝ) := hb
    _ ≤ (2 : ℝ)^r := by
      push_cast
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show ((y : ℚ) : ℝ) ≤ 1 by exact_mod_cast hu.2)
          (show 0 ≤ (2 : ℝ)^r by positivity)

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Select the interval of cumulative integer weights that contains the ticket.
Tickets beyond the total mass return the list length. -/
def weightedChoice : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, r => if r < w then 0 else 1 + weightedChoice ws (r-w)

theorem weightedChoice_interval (ws : List ℕ) (r i : ℕ) (hi : i < ws.length) :
    weightedChoice ws r = i ↔ (ws.take i).sum ≤ r ∧ r < (ws.take (i+1)).sum := by
  induction ws generalizing r i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => by_cases h : r < w <;> simp [weightedChoice,h]
    | succ i =>
      have hil : i < ws.length := by simp at hi; omega
      by_cases h : r < w
      · simp [weightedChoice, h, List.take_succ_cons, Nat.not_le_of_gt
          (show r < w + (ws.take i).sum by omega)]
      · simp only [weightedChoice,h,if_false,List.take_succ_cons,List.sum_cons]
        rw [show 1 + weightedChoice ws (r-w) = i+1 ↔ weightedChoice ws (r-w) = i by omega, ih _ _ hil]
        omega

private theorem take_succ_sum_eq (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    (ws.take (i+1)).sum = (ws.take i).sum + ws[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

private theorem take_sum_le_total (ws : List ℕ) (n : ℕ) :
    (ws.take n).sum ≤ ws.sum := by
  calc
    _ ≤ (ws.take n).sum + (ws.drop n).sum := by omega
    _ = _ := by rw [← List.sum_append, List.take_append_drop]

/-- Tickets in an output's fiber are in bijection with the locations in its
cumulative interval. -/
def weightedChoice_fiberEquiv (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    {r : Fin ws.sum // weightedChoice ws r.val = i} ≃ Fin ws[i] where
  toFun r :=
    ⟨r.val.val - (ws.take i).sum, by
      have hi' := (weightedChoice_interval ws r.val.val i hi).mp r.property
      rw [take_succ_sum_eq ws i hi] at hi'
      omega⟩
  invFun x :=
    let r := (ws.take i).sum + x.val
    have hr : r < (ws.take (i+1)).sum := by
      dsimp [r]
      rw [take_succ_sum_eq ws i hi]
      exact Nat.add_lt_add_left x.isLt _
    ⟨⟨r, hr.trans_le (take_sum_le_total ws _)⟩,
      (weightedChoice_interval ws r i hi).mpr ⟨by dsimp [r]; omega, hr⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply Fin.ext
    have hl := ((weightedChoice_interval ws r.val.val i hi).mp r.property).1
    change (ws.take i).sum + (r.val.val - (ws.take i).sum) = r.val.val
    omega
  right_inv x := by
    apply Fin.ext
    change (ws.take i).sum + x.val - (ws.take i).sum = x.val
    omega

/-- Uniform tickets produce exactly the normalized integer weights. -/
theorem weightedChoice_uniform_apply (ws : List ℕ) [NeZero ws.sum]
    (i : ℕ) (hi : i < ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (fun r => weightedChoice ws r.val)).toOuterMeasure {i}
      = (ws[i] : ℝ≥0∞) / (ws.sum : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  let E : (↑((fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' {i} : Set (Fin ws.sum))) ≃ Fin ws[i] :=
    weightedChoice_fiberEquiv ws i hi
  rw [Fintype.card_congr E, Fintype.card_fin, Fintype.card_fin]

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private abbrev ChoiceState := ℕ × ℕ × Bool

private def choiceStep (p : ChoiceState × ℕ) : ChoiceState :=
  if p.1.2.2 then p.1 else
    if p.1.2.1 < p.2 then (p.1.1,p.1.2.1,true)
    else (p.1.1+1,p.1.2.1-p.2,false)

private theorem poly_choiceStep : Poly choiceStep := by
  unfold choiceStep
  fun_prop

private theorem bits_length_add_one_le (n : ℕ) :
    (n+1).bits.length ≤ n.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := Nat.lt_size_self n
  have hpos : 0 < 2^n.size := by positivity
  omega

private theorem choiceStep_length (s : ChoiceState) (w : ℕ) :
    (enc (choiceStep (s,w))).length ≤ (enc s).length + 2 := by
  have h (a : ChoiceState) : (enc a).length =
      2*a.1.bits.length + 2*a.2.1.bits.length + 3 := by
    change (encodePair Nat.bits (encodePair Nat.bits encodeBool) a).length = _
    simp only [encodePair_length, encodeBool, List.length_cons, List.length_nil]
    omega
  rw [h,h]
  unfold choiceStep
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · dsimp
      have h1 := bits_length_add_one_le s.1
      have h2 : (s.2.1-w).bits.length ≤ s.2.1.bits.length := by
        simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le s.2.1 w)
      omega

private theorem choiceFold_done (ws : List ℕ) (i r : ℕ) :
    ws.foldl (fun s w => choiceStep (s,w)) (i,r,true) = (i,r,true) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [choiceStep] using ih

private theorem choiceFold_index (ws : List ℕ) (i r : ℕ) :
    (ws.foldl (fun s w => choiceStep (s,w)) (i,r,false)).1 = i + weightedChoice ws r := by
  induction ws generalizing i r with
  | nil => simp [weightedChoice]
  | cons w ws ih =>
    by_cases h : r < w
    · have hs : choiceStep ((i,r,false),w) = (i,r,true) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, choiceFold_done]
      simp [weightedChoice,h]
    · have hs : choiceStep ((i,r,false),w) = (i+1,r-w,false) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, ih]
      simp [weightedChoice,h,Nat.add_assoc]

/-- The unranking function for cumulative integer weights is realized by a
uniform polynomial-time Boolean-stack program with binary tickets and weights. -/
theorem weightedChoice_poly : Poly (fun p : List ℕ × ℕ => weightedChoice p.1 p.2) := by
  have hFold : Poly (fun p : List ℕ × ChoiceState => p.1.foldl (fun s w => choiceStep (s,w)) p.2) :=
    ⟨poly_choiceStep.program.listFoldLinear 0 2 (fun s w => by
      have h := choiceStep_length s w
      change (enc (choiceStep (s,w))).length ≤ (enc s).length + 2*(2*w.bits.length+1)
      omega)⟩
  let prepare : List ℕ × ℕ → List ℕ × ChoiceState := fun p => (p.1,0,p.2,false)
  have hprepare : Poly prepare := by unfold prepare; fun_prop
  have hP := Poly.comp (f := fun x : ChoiceState => x.1) Poly.fst (Poly.comp hFold hprepare)
  exact ⟨hP.program.congr _ (fun p => by
    change (p.1.foldl (fun s w => choiceStep (s,w)) (0,p.2,false)).1 = _
    simpa only [zero_add] using choiceFold_index p.1 0 p.2)⟩

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Deterministic modular reduction of a uniformly chosen finite integer. -/
def residueOfFin {R q : ℕ} (hq : 0 < q) (x : Fin R) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ hq⟩

private theorem residue_preimage_card_bounds {R q : ℕ} (hq : 0 < q)
    (S : Set (Fin q)) [Fintype S] [Fintype ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R))] :
    Fintype.card S * (R / q) ≤ Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ∧
      Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ≤
        Fintype.card S * (R / q + 1) := by
  classical
  let L : S × Fin (R/q) → ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) := fun x =>
    let b := x.2.val
    let r := x.1.val.val
    have hr : r < q := x.1.val.isLt
    have hb : b*q+r < R := by
      calc
        _ < (b+1)*q := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (R/q)*q := Nat.mul_le_mul_right _ x.2.isLt
        _ ≤ R := Nat.div_mul_le_self _ _
    ⟨⟨b*q+r,hb⟩, by
      change residueOfFin hq ⟨b*q+r,hb⟩ ∈ S
      have hEq : residueOfFin hq ⟨b*q+r,hb⟩ = x.1.val := by
        apply Fin.ext
        change (b*q+r)%q = r
        rw [Nat.mul_comm b q, Nat.mul_add_mod, Nat.mod_eq_of_lt x.1.val.isLt]
      rw [hEq]
      exact x.1.property⟩
  let U : ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) → S × Fin (R/q+1) := fun x =>
    (⟨residueOfFin hq x.val, x.property⟩,
      ⟨x.val.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩)
  have hL : Function.Injective L := by
    intro a b hab
    have hnum :
        a.2.val*q+a.1.val.val = b.2.val*q+b.1.val.val := congrArg (fun x => x.val.val) hab
    apply Prod.ext
    · apply Subtype.ext
      apply Fin.ext
      have he := congrArg (fun x : ℕ => x % q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt a.1.val.isLt,
        Nat.mod_eq_of_lt b.1.val.isLt] using he
    · apply Fin.ext
      have he := congrArg (fun x : ℕ => x / q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.1.val.isLt,
        Nat.div_eq_of_lt b.1.val.isLt, Nat.add_zero] using he
  have hU : Function.Injective U := by
    intro a b hab
    have hm : a.val.val % q = b.val.val % q := congrArg (fun x => x.1.val.val) hab
    have hd : a.val.val / q = b.val.val / q := congrArg (fun x => x.2.val) hab
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.mod_add_div a.val.val q, ← Nat.mod_add_div b.val.val q, hm, hd]
  constructor
  · have h := Fintype.card_le_of_injective L hL
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  · have h := Fintype.card_le_of_injective U hU
    simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Reducing an integer uniformly sampled below a positive cap $R$ modulo
$q$ changes the probability of any event by at most $q/R$. With $R=2^b$,
this is an explicit finite-coin bound and does not assume a power-of-two modulus. -/
theorem uniform_mod_event_error {R q : ℕ} [NeZero R] [NeZero q] (S : Set (Fin q)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      (residueOfFin (Nat.pos_of_ne_zero (NeZero.ne q)))).toOuterMeasure S).toReal -
      ((PMF.uniformOfFintype (Fin q)).toOuterMeasure S).toReal| ≤ (q : ℝ) / R := by
  classical
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let A : Set (Fin R) := (residueOfFin hq) ⁻¹' S
  let a : ℕ := Fintype.card S
  let c : ℕ := Fintype.card A
  let ℓ := R/q
  let u := R%q
  obtain ⟨hl,hu⟩ := residue_preimage_card_bounds (R:=R) hq S
  change a*ℓ ≤ c at hl
  change c ≤ a*(ℓ+1) at hu
  have ha : a ≤ q := by
    have h := Fintype.card_le_of_injective ((↑) : S → Fin q) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact h
  have hC : (0 : ℝ) < R := by exact_mod_cast hR
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  have hu' : (u : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt R hq).le
  have hℓ : (R : ℝ) = (q : ℝ)*ℓ + u := by exact_mod_cast (Nat.div_add_mod R q).symm
  have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha
  have hlow : (a : ℝ) * ℓ ≤ c := by exact_mod_cast hl
  have hhigh : (c : ℝ) ≤ (a : ℝ) * ((ℓ : ℝ)+1) := by exact_mod_cast hu
  have hmulL := mul_le_mul_of_nonneg_right hlow hQ.le
  have hmulU := mul_le_mul_of_nonneg_right hhigh hQ.le
  have haQ := mul_le_mul_of_nonneg_right ha' hQ.le
  have hau := mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ a)
  have hau0 : (0 : ℝ) ≤ (a : ℝ)*u := by positivity
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]
  change |(c : ℝ) / R - (a : ℝ) / q| ≤ (q : ℝ)/R
  have hnum : |(c : ℝ) * q - (a : ℝ) * R| ≤ (q : ℝ)*q := by
    rw [abs_le, hℓ]
    constructor <;> nlinarith
  have hdiv : (c : ℝ)/R - (a : ℝ)/q = ((c : ℝ)*q - (a : ℝ)*R)/((R : ℝ)*q) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos (mul_pos hC hQ)]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

theorem weightedChoice_lt_length (ws : List ℕ) (r : ℕ) (hr : r < ws.sum) :
    weightedChoice ws r < ws.length := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w ws ih =>
    rw [List.sum_cons] at hr
    by_cases h : r < w
    · simp [weightedChoice,h]
    · have h' := ih (r-w) (by omega)
      simp only [weightedChoice, h, if_false, List.length_cons]
      omega

/-- The weighted output for a ticket strictly below the total mass. -/
def weightedOutput (ws : List ℕ) (r : Fin ws.sum) : Fin ws.length :=
  ⟨weightedChoice ws r.val, weightedChoice_lt_length ws r.val r.isLt⟩

private theorem weightedOutput_apply (ws : List ℕ) [NeZero ws.sum] (i : Fin ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)) i =
      (ws[i.val] : ℝ≥0∞)/(ws.sum : ℝ≥0∞) := by
  have hK :
      (weightedOutput ws) ⁻¹' {i} =
        (fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' ({i.val} : Set ℕ) := by
    ext r
    simp [weightedOutput, Fin.ext_iff]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    hK, ← PMF.toOuterMeasure_map_apply]
  exact weightedChoice_uniform_apply ws i.val i.isLt

/-- With a uniform ticket in range, an event has its normalized sum of weights. -/
theorem weightedOutput_event (ws : List ℕ) [NeZero ws.sum] (S : Finset (Fin ws.length)) :
    (((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)).toOuterMeasure (S : Set (Fin ws.length))).toReal =
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe]
  simp_rw [weightedOutput_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp

/-- A uniform finite random seed can be used for the weighted sampler by a
single modular reduction, adding at most total weight divided by seed count
to the error of any event. -/
theorem weightedOutput_seed_error {R : ℕ} [NeZero R] (ws : List ℕ) [NeZero ws.sum]
    (S : Finset (Fin ws.length)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
        (S : Set (Fin ws.length))).toReal -
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ (ws.sum : ℝ)/R := by
  rw [← weightedOutput_event ws S, ← PMF.map_comp, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply (p := PMF.uniformOfFintype (Fin ws.sum))]
  exact uniform_mod_event_error ((weightedOutput ws) ⁻¹' (S : Set (Fin ws.length)))

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

private theorem abs_sum_weights_sub_le {α : Type} (S : Finset α) (w v : α → ℝ) (δ : ℝ)
    (h : ∀ i ∈ S, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) - (∑ i ∈ S, v i)| ≤ (S.card : ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i-v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, δ := Finset.sum_le_sum h
    _ = _ := by simp

/-- Perturbing every weight by at most δ perturbs every event probability by
at most twice the alphabet size times δ, when both weight sums are at least one. -/
theorem normalized_weights_event_error {α : Type} (K S : Finset α) (hS : S ⊆ K)
    (w v : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hv : ∀ i ∈ K, 0 ≤ v i)
    (hW : 1 ≤ ∑ i ∈ K, w i) (hV : 1 ≤ ∑ i ∈ K, v i)
    (h : ∀ i ∈ K, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) / (∑ i ∈ K, w i) - (∑ i ∈ S, v i) / (∑ i ∈ K, v i)| ≤
      2 * (K.card : ℝ) * δ := by
  let A := ∑ i ∈ K, w i
  let B := ∑ i ∈ K, v i
  let a := ∑ i ∈ S, w i
  let b := ∑ i ∈ S, v i
  let C := (K.card : ℝ)*δ
  change 1 ≤ A at hW
  change 1 ≤ B at hV
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hC : 0 ≤ C := by positivity
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i hi => hv i (hS hi)
  have hbB : b ≤ B := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hv i hi)
  have hab : |a-b| ≤ C :=
    (abs_sum_weights_sub_le S w v δ (fun x hx => h x (hS hx))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) hδ)
  have hBA : |B-A| ≤ C := by
    rw [abs_sub_comm]
    exact abs_sum_weights_sub_le K w v δ h
  have heq : a/A-b/B = (a-b)/A + (b/B)*((B-A)/A) := by field_simp; ring
  have ht : b/B ≤ 1 := (div_le_one₀ hB).mpr hbB
  have ht' : 0 ≤ b/B := div_nonneg hb0 hB.le
  change |a/A-b/B| ≤ 2 * (K.card : ℝ) * δ
  rw [heq]
  calc
    _ ≤ |(a-b)/A| + |(b/B)*((B-A)/A)| := abs_add_le ..
    _ ≤ C + C := by
      apply add_le_add
      · rw [abs_div, abs_of_pos hA]
        exact (div_le_div_of_nonneg_right hab hA.le).trans (div_le_self hC hW)
      · rw [abs_mul, abs_of_nonneg ht', abs_div, abs_of_pos hA]
        refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hA.le) ht).trans ?_
        exact (div_le_div_of_nonneg_right hBA hA.le).trans (div_le_self hC hW)
    _ = _ := by dsimp [C]; ring

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem gaussW_le_dyadic_tail (σ : ℝ) (hσ : 0 < σ) (z : ℤ)
    (h : 2 * σ^2 ≤ (z.natAbs : ℝ)) :
    gaussW σ z ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
  have h_abs : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hden : 0 < 2 * σ^2 := by positivity
  have hfrac : (z.natAbs : ℝ) ≤ (z : ℝ)^2 / (2 * σ^2) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (z.natAbs : ℝ) * (z.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ z.natAbs by positivity)
      _ = (z : ℝ)^2 := by rw [← pow_two, h_abs, sq_abs]
  calc
    gaussW σ z ≤ Real.exp (-(z.natAbs : ℝ)) := by
      unfold gaussW
      apply Real.exp_le_exp.mpr
      exact (by simpa only [neg_div] using neg_le_neg hfrac)
    _ = (Real.exp (-1)) ^ z.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
      rw [Real.exp_neg]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr Real.exp_one_gt_two.le) _

private theorem summable_dyadic_nat_tail (T : ℕ) :
    Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) := by
  have hf : (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) =
      {n : ℕ | T ≤ n}.indicator (fun n => ((2 : ℝ)⁻¹)^n) := by
    funext n
    by_cases hn : T ≤ n <;> simp [Set.indicator, hn]
  rw [hf]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).indicator _

private theorem sum_dyadic_int_tail (T : ℕ) (hT : 0 < T) :
    (∑' z : ℤ, if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0) =
      4 * ((2 : ℝ)⁻¹)^T := by
  let f : ℕ → ℝ := fun n => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0
  have hS : Summable f := summable_dyadic_nat_tail T
  have h0 : f 0 = 0 := by simp [f, hT.not_ge]
  have hZ : Summable (fun z : ℤ => f z.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hS
    · simpa using hS
  change (∑' z : ℤ, f z.natAbs) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun z => by simp) hZ]
  simp only [Int.natAbs_zero, Int.natAbs_natCast, h0, zero_add]
  rw [tsum_pnat_eq_tsum_of_eq_zero h0, show (∑' n : ℕ, f n) = 2 * ((2 : ℝ)⁻¹)^T from
    tsum_geometric_inv_two_ge T]
  ring

/-- A polynomial cutoff suffices for the exact discrete Gaussian used by
the mission. At any integer threshold $T\ge 2\sigma^2$, the mass of
$|z|\ge T$ is bounded by $4\cdot 2^{-T}$. -/
theorem discrete_gaussian_dyadic_tail (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ)) :
    (dGauss σ).toOuterMeasure {z | T ≤ z.natAbs} ≤
      ENNReal.ofReal (4 * ((2 : ℝ)⁻¹)^T) := by
  classical
  have hT' : 0 < T := by
    by_contra h
    have ht : T = 0 := by omega
    have hpos : 0 < 2 * σ^2 := by positivity
    simp [ht] at hT
    linarith
  let f : ℤ → ℝ := fun z => if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0
  have hfN : Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) :=
    summable_dyadic_nat_tail T
  have hfZ : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f] using hfN
    · simpa [f] using hfN
  have hf0 : ∀ z, 0 ≤ f z := by intro z; unfold f; split <;> positivity
  have hz1 : (1 : ℝ≥0∞) ≤ ∑' z : ℤ, ENNReal.ofReal (gaussW σ z) := by
    have h0 := ENNReal.le_tsum (f := fun z : ℤ => ENNReal.ofReal (gaussW σ z)) 0
    simpa [gaussW] using h0
  have hdinv : (∑' z : ℤ, ENNReal.ofReal (gaussW σ z))⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_inv.mpr hz1
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' z : ℤ, ENNReal.ofReal (f z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases htz : T ≤ z.natAbs
      · rw [Set.indicator_of_mem (show z ∈ {z : ℤ | T ≤ z.natAbs} from htz)]
        simp only [dGauss, dif_pos hσ, PMF.normalize_apply, f, if_pos htz]
        calc
          _ ≤ ENNReal.ofReal (gaussW σ z) * 1 := by gcongr
          _ ≤ _ := by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal
              (gaussW_le_dyadic_tail σ hσ z (hT.trans (by exact_mod_cast htz)))
      · simp [Set.indicator, htz, f]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfZ]
      exact congrArg ENNReal.ofReal (sum_dyadic_int_tail T hT')

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem pmf_mass_univ {α : Type} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

private theorem pmf_mass_le_one {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  calc
    _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := pmf_mass_univ p

private theorem pmf_mass_split {α : Type} (p : PMF α) (S U : Set α) :
    p.toOuterMeasure S = p.toOuterMeasure (S ∩ U) + p.toOuterMeasure (S ∩ Uᶜ) := by
  classical
  simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [Set.indicator, hS, hU]

theorem pmf_filter_event {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    (p.filter U h).toOuterMeasure S = p.toOuterMeasure (S∩U) / p.toOuterMeasure U := by
  classical
  simp only [PMF.toOuterMeasure_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [PMF.filter_apply, Set.indicator, hS, hU]

/-- Conditioning a discrete distribution on a nonempty-in-support event changes
every event's probability by at most the probability of the excluded set. -/
theorem pmf_filter_event_error {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    |(p.toOuterMeasure S).toReal - ((p.filter U h).toOuterMeasure S).toReal| ≤
      (p.toOuterMeasure Uᶜ).toReal := by
  let a := (p.toOuterMeasure (S∩U)).toReal
  let b := (p.toOuterMeasure (S∩Uᶜ)).toReal
  let t := (p.toOuterMeasure Uᶜ).toReal
  let z := (p.toOuterMeasure U).toReal
  have hz : 0 < z := by
    obtain ⟨u,hu,hp⟩ := h
    have hp' : 0 < p u := pos_iff_ne_zero.2 hp
    have hl : p u ≤ p.toOuterMeasure U := by
      rw [PMF.toOuterMeasure_apply]
      simpa [Set.indicator_of_mem hu] using ENNReal.le_tsum (f := U.indicator p) u
    exact ENNReal.toReal_pos (ne_of_gt (hp'.trans_le hl))
      (ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top))
  have hz1 : z ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (by
      exact ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top)) (by simp)).2
      (pmf_mass_le_one p U)
  have hfin (T : Set α) : p.toOuterMeasure T ≠ ⊤ :=
    ne_of_lt ((pmf_mass_le_one p T).trans_lt ENNReal.one_lt_top)
  have hsum : (p.toOuterMeasure S).toReal = a+b := by
    rw [pmf_mass_split p S U, ENNReal.toReal_add (hfin _) (hfin _)]
  have hzT : z+t = 1 := by
    have hu := pmf_mass_split p Set.univ U
    simp only [Set.univ_inter] at hu
    have huR := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (hfin _) (hfin _)] at huR
    simpa only [pmf_mass_univ, ENNReal.toReal_one] using huR.symm
  have haZ : a ≤ z :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbT : b ≤ t :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have hcond : ((p.filter U h).toOuterMeasure S).toReal = a/z := by
    rw [pmf_filter_event p S U h, ENNReal.toReal_div]
  rw [hsum, hcond, abs_le]
  have hq1 : a/z ≤ 1 := (div_le_one₀ hz).2 haZ
  have hq0 : 0 ≤ a/z := div_nonneg ha0 hz.le
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hqa : a/z - a = (a/z)*t := by
    have h := div_mul_cancel₀ a hz.ne'
    calc
      _ = (a/z)-(a/z)*z := by rw [h]
      _ = (a/z)*(1-z) := by ring
      _ = _ := by rw [show 1-z=t by linarith]
  have hd0 : 0 ≤ a/z-a := hqa.symm ▸ mul_nonneg hq0 ht0
  have hdT : a/z-a ≤ t := hqa.symm ▸ mul_le_of_le_one_left ht0 hq1
  constructor <;> linarith

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

private theorem gauss_point_toReal (σ : ℝ) (hσ : 0 < σ) (z : ℤ) :
    (dGauss σ z).toReal = gaussW σ z / (∑' x : ℤ, gaussW σ x) := by
  have hn : ∀ z, 0 ≤ gaussW σ z := fun _ => (Real.exp_pos _).le
  have hsum : 0 ≤ ∑' x : ℤ, gaussW σ x := tsum_nonneg hn
  simp only [dGauss, dif_pos hσ, PMF.normalize_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← ENNReal.ofReal_tsum_of_nonneg hn (gaussW_summable σ hσ),
    ENNReal.toReal_ofReal (hn _), ENNReal.toReal_ofReal hsum, div_eq_mul_inv]

private theorem pmf_event_range_sum {ι α : Type} [Fintype ι] (p : PMF α)
    (e : ι → α) (he : Function.Injective e) (S : Set α) [DecidablePred (fun i => e i ∈ S)] :
    (p.toOuterMeasure (S ∩ Set.range e)).toReal =
      ∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), (p (e i)).toReal := by
  classical
  let g : α → ℝ≥0∞ := (S ∩ Set.range e).indicator p
  have hg : Function.support g ⊆ Set.range e := by
    intro x hx
    by_contra h
    exact hx (by simp [g, h])
  rw [PMF.toOuterMeasure_apply, ← he.tsum_eq hg, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : e i ∈ S <;> simp [g, h]
  · intro i _
    by_cases h : e i ∈ S <;> simp [g, h, PMF.apply_ne_top]

private theorem gauss_filtered_event_weights {ι : Type} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (e : ι → ℤ) (he : Function.Injective e)
    (S : Set ℤ) [DecidablePred (fun i => e i ∈ S)]
    (hU : ∃ z ∈ Set.range e, z ∈ (dGauss σ).support) :
    (((dGauss σ).filter (Set.range e) hU).toOuterMeasure S).toReal =
      (∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), gaussW σ (e i)) /
        (∑ i : ι, gaussW σ (e i)) := by
  rw [pmf_filter_event, ENNReal.toReal_div, pmf_event_range_sum (dGauss σ) e he S]
  have hu := pmf_event_range_sum (dGauss σ) e he Set.univ
  simp at hu
  rw [hu]
  simp_rw [gauss_point_toReal σ hσ, ← Finset.sum_div]
  have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
    (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [div_div_div_cancel_right₀ hsum.ne']

/-- Quantitative finite-coin realization of a scalar discrete Gaussian from a
bounded alphabet and dyadically rounded integer weights. The three terms cover
Gaussian tails, normalization of the rounded weights, and the uniform ticket
generated from finitely many fair coins. -/
theorem discreteGaussian_finite_seed_event_error {R : ℕ} [NeZero R] (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ))
    (ws : List ℕ) [NeZero ws.sum] (e : Fin ws.length → ℤ)
    (he : Function.Injective e) (hRange : Set.range e = {z : ℤ | z.natAbs ≤ T})
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 ≤ δ) (hSum : C ≤ (ws.sum : ℝ))
    (hApprox : ∀ i : Fin ws.length, |gaussW σ (e i) - (ws[i.val] : ℝ)/C| ≤ δ)
    (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (e ∘ weightedOutput ws ∘ residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum)))).toOuterMeasure S).toReal -
      ((dGauss σ).toOuterMeasure S).toReal| ≤
        (ws.sum : ℝ)/R + 2 * (ws.length : ℝ) * δ + 4 * ((2 : ℝ)⁻¹)^T := by
  classical
  let U := Set.range e
  have hzU : (0 : ℤ) ∈ U := by simp [U, hRange]
  have hU : ∃ z ∈ U, z ∈ (dGauss σ).support := by
    refine ⟨0, hzU, ?_⟩
    have hr := gauss_point_toReal σ hσ 0
    have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
      (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    have hr' : 0 < (dGauss σ 0).toReal := by
      rw [hr]
      exact div_pos (Real.exp_pos _) hsum
    exact (PMF.mem_support_iff _ _).2 (fun h => by rw [h, ENNReal.toReal_zero] at hr'; exact (lt_irrefl _) hr')
  let A : Finset (Fin ws.length) := Finset.univ.filter (fun i => e i ∈ S)
  have hseed := weightedOutput_seed_error (R:=R) ws A
  have hS : (A : Set (Fin ws.length)) = e ⁻¹' S := by ext i; simp [A]
  rw [hS] at hseed
  rw [show e ∘ weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum)) =
      e ∘ (weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum))) by rfl,
    ← PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have hfiltered := gauss_filtered_event_weights σ hσ e he S hU
  have hweightsSum : (∑ i : Fin ws.length, (ws[i.val] : ℝ)) = (ws.sum : ℝ) := by
    have hh := List.sum_ofFn (f := fun i : Fin ws.length => ws[i.val])
    rw [List.ofFn_getElem] at hh
    exact_mod_cast hh.symm
  have hw0 : 1 ≤ ∑ i : Fin ws.length, gaussW σ (e i) := by
    obtain ⟨i0,hi0⟩ := hzU
    have h0 : gaussW σ (e i0) = 1 := by simp [hi0,gaussW]
    rw [← h0]
    exact Finset.single_le_sum (f := fun i : Fin ws.length => gaussW σ (e i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hw1 : 1 ≤ ∑ i : Fin ws.length, (ws[i.val] : ℝ)/C := by
    rw [← Finset.sum_div, hweightsSum]
    exact (le_div_iff₀ hC).2 (by simpa using hSum)
  have hweights := normalized_weights_event_error Finset.univ A (Finset.subset_univ A)
    (fun i => gaussW σ (e i)) (fun i => (ws[i.val] : ℝ)/C) δ hδ
      (fun i _ => div_nonneg (by positivity) hC.le) hw0 hw1 (fun i _ => hApprox i)
  rw [← Finset.sum_div, ← Finset.sum_div, hweightsSum,
    div_div_div_cancel_right₀ hC.ne'] at hweights
  change |(∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i)) -
    (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ _ at hweights
  have hGE := pmf_filter_event_error (dGauss σ) S U hU
  have hTail := discrete_gaussian_dyadic_tail σ hσ T hT
  have hIncl : Uᶜ ⊆ {z : ℤ | T ≤ z.natAbs} := by
    intro z hz
    have hz' : ¬ z.natAbs ≤ T := by simpa [U,hRange] using hz
    exact (lt_of_not_ge hz').le
  have hvalTail := (dGauss σ).toOuterMeasure.mono hIncl
  have hTotalTail : ((dGauss σ).toOuterMeasure Uᶜ).toReal ≤ 4 * ((2 : ℝ)⁻¹)^T := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hvalTail.trans hTail)
  rw [hfiltered] at hGE
  rw [Finset.card_univ, Fintype.card_fin] at hweights
  let P := (((PMF.uniformOfFintype (Fin R)).map
    ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
      (e ⁻¹' S)).toReal
  let W := (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)
  let G := (∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i))
  let O := ((dGauss σ).toOuterMeasure S).toReal
  change |P-W| ≤ (ws.sum : ℝ)/R at hseed
  change |G-W| ≤ 2 * (ws.length : ℝ) * δ at hweights
  change |O-G| ≤ ((dGauss σ).toOuterMeasure Uᶜ).toReal at hGE
  change |P-O| ≤ _
  have h1 := abs_sub_le P W O
  have h2 := abs_sub_le W G O
  rw [abs_sub_comm W G, abs_sub_comm G O] at h2
  linarith

end PPSLattice

end

section

set_option autoImplicit false

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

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

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators

/-- The Gaussian exponent as a rational number for one offset in [-T,T]. -/
def gaussianMagnitude (σ T i : ℕ) : ℚ :=
  ((i : ℚ)-(T : ℚ))^2 / (2 * (σ : ℚ)^2)

/-- A nonnegative integer approximation to each unnormalized Gaussian weight. -/
def gaussianWeights (σ T r : ℕ) : List ℕ :=
  (List.range (2*T+1)).map (fun i => integerExpNegative (gaussianMagnitude σ T i) (T^2+1) r)

private def tableClock (xs : Clock) : Clock := xs ++ xs ++ [false]

private def scaleClock (xs : Clock) : Clock := (xs.flatMap fun _ => xs) ++ [false]

private theorem tableClock_length (xs : Clock) : (tableClock xs).length = 2 * xs.length + 1 := by
  simp [tableClock, two_mul, Nat.add_assoc]

private theorem scaleClock_length (xs : Clock) : (scaleClock xs).length = xs.length^2+1 := by
  have h : ∀ ys : Clock, (ys.flatMap fun _ => xs).length = ys.length * xs.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [scaleClock,h,pow_two]

private theorem poly_tableClock : Poly tableClock := by unfold tableClock; fun_prop

private theorem poly_scaleClock : Poly scaleClock := by
  have hflat : Poly (fun xs : Clock => xs.flatMap fun _ => xs) :=
    Poly.list_flatMap (show Poly (fun p : Clock × Bool => p.1) from Poly.fst) Poly.identity
  exact Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
    (Poly.pair hflat (Automatic.Poly.const ([false] : Clock)))

private abbrev WeightRequest := ℕ × Clock × Clock

private theorem poly_gaussianMagnitude :
    Poly (fun p : WeightRequest × ℕ => gaussianMagnitude p.1.1 p.1.2.1.length p.2) := by
  unfold gaussianMagnitude
  simp only [pow_two]
  fun_prop

theorem gaussianWeights_clock_poly :
    Poly (fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length) := by
  have htab : Poly (fun p : WeightRequest => tableClock p.2.1) :=
    Poly.comp (f := tableClock) poly_tableClock (by fun_prop)
  have hpos := Poly.comp (f := fun xs : Clock => List.range xs.length) Poly.list_indices htab
  have hscale : Poly (fun p : WeightRequest × ℕ => scaleClock p.1.2.1) :=
    Poly.comp (f := scaleClock) poly_scaleClock (by fun_prop)
  have hwgt := Poly.comp (f := fun p : ℚ × Clock × Clock =>
      integerExpNegative p.1 p.2.1.length p.2.2.length) integerExpNegative_clock_poly
      (Poly.pair poly_gaussianMagnitude
        (Poly.pair hscale (show Poly (fun p : WeightRequest × ℕ => p.1.2.2) by fun_prop)))
  let w (p : WeightRequest) (i : ℕ) :=
    integerExpNegative (gaussianMagnitude p.1 p.2.1.length i)
      (scaleClock p.2.1).length p.2.2.length
  have hn : Poly (fun p : WeightRequest × ℕ => w p.1 p.2) := hwgt
  exact ⟨(Poly.list_map (f := w) hn hpos).program.congr _ (fun p => by
    simp [w,gaussianWeights,tableClock_length,scaleClock_length])⟩

/-- Sample from dyadically approximated Gaussian weights using a binary
ticket. The resulting integer is recovered by subtracting T from the offset. -/
def scalarGaussianOffset (σ T r ticket : ℕ) : ℕ :=
  let ws := gaussianWeights σ T r
  weightedChoice ws (ticket % ws.sum)

theorem scalarGaussianOffset_clock_poly :
    Poly (fun p : WeightRequest × Clock =>
      scalarGaussianOffset p.1.1 p.1.2.1.length p.1.2.2.length (Word.value p.2)) := by
  have hw := Poly.comp (f := fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length)
    gaussianWeights_clock_poly (Poly.fst (α:=WeightRequest) (β:=Clock))
  have ht := Poly.comp (f := Word.value) poly_wordValue (Poly.snd (α:=WeightRequest) (β:=Clock))
  have hsum := Poly.comp (f := List.sum) poly_nat_sum hw
  have hrem := Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair ht hsum)
  exact Poly.comp weightedChoice_poly (Poly.pair hw hrem)

private theorem gaussianWeights_len (σ T r : ℕ) : (gaussianWeights σ T r).length = 2*T+1 := by
  simp [gaussianWeights]

private theorem gaussianWeights_mid (σ T r : ℕ) :
    (gaussianWeights σ T r)[T]'(by rw [gaussianWeights_len]; omega) = 2^r := by
  simp [gaussianWeights, gaussianMagnitude, integerExpNegative_zero]

private theorem gaussianWeights_sum_ge (σ T r : ℕ) : 2^r ≤ (gaussianWeights σ T r).sum := by
  let ws := gaussianWeights σ T r
  have hws := gaussianWeights_len σ T r
  let i : Fin ws.length := ⟨T, by change T < (gaussianWeights σ T r).length; rw [hws]; omega⟩
  have hi : ws[i.val] = 2^r := gaussianWeights_mid σ T r
  change 2^r ≤ ws.sum
  rw [← hi]
  have hf := List.sum_ofFn (f := fun j : Fin ws.length => ws[j.val])
  rw [List.ofFn_getElem] at hf
  rw [hf]
  exact Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem gaussianIndex_range (σ T r : ℕ) :
    Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) =
      {z | z.natAbs ≤ T} := by
  have hf := gaussianWeights_len σ T r
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < 2*T+1 := i.isLt.trans_eq hf
    change ((i.val : ℤ)-T).natAbs ≤ T
    have h : |(i.val : ℤ)-T| ≤ (T : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast (show ((((i.val : ℤ)-T).natAbs : ℕ) : ℤ) ≤ (T : ℤ) by
      rw [Int.natCast_natAbs]; exact h)
  · intro hz
    have hz' : |z| ≤ (T : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
    have hi : (z+T).toNat < (gaussianWeights σ T r).length := by rw [hf]; omega
    refine ⟨⟨(z+T).toNat, hi⟩, ?_⟩
    change ((z+T).toNat : ℤ)-(T : ℤ) = z
    omega

/-- Explicit scalar Gaussian sampler guarantee: each output event differs from
the exact mission Gaussian by at most the sum of the ticket, rounding and tail
errors. The seed count can be any positive power of two. -/
theorem scalarGaussianOffset_event_error {R : ℕ} [NeZero R]
    (σ T r : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/R + 4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r +
          4*((2 : ℝ)⁻¹)^T := by
  let ws := gaussianWeights σ T r
  let e : Fin ws.length → ℤ := fun i => (i.val : ℤ)-T
  have hw : 2^r ≤ ws.sum := gaussianWeights_sum_ge σ T r
  let : NeZero ws.sum := ⟨by
    have hpos : 0 < 2^r := by positivity
    omega⟩
  have he : Function.Injective e := by
    intro x y h
    apply Fin.ext
    change (x.val : ℤ)-T = (y.val : ℤ)-T at h
    omega
  have hs : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hTR : 2*(σ : ℝ)^2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hC : (0 : ℝ) < 2^r := by positivity
  have hApp (i : Fin ws.length) :
      |gaussW (σ : ℝ) (e i) - (ws[i.val] : ℝ)/(2 : ℝ)^r| ≤ 2 * ((2 : ℝ)⁻¹)^r := by
    let x := gaussianMagnitude σ T i.val
    have hReal : (x : ℝ) = ((e i : ℤ) : ℝ)^2 / (2*(σ : ℝ)^2) := by
      norm_num [x, gaussianMagnitude, e]
    have h0 : 0 ≤ x := by
      unfold x gaussianMagnitude
      positivity
    have hDom : (e i).natAbs ≤ T := by
      have h := Set.mem_range_self (f := e) i
      change e i ∈ Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) at h
      simpa [gaussianIndex_range] using h
    have hDomR : |((e i : ℤ) : ℝ)| ≤ (T : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hDom
    have hLT : (x : ℝ) ≤ ((T^2+1 : ℕ) : ℝ) := by
      rw [hReal]
      have hσ' : (0 : ℝ) < σ := by linarith
      have hden : 1 ≤ 2*(σ : ℝ)^2 := by nlinarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hDomR 2
      rw [sq_abs] at hsq
      exact (div_le_self (sq_nonneg _) hden).trans (by push_cast; linarith)
    have hx : x ≤ ((T^2+1 : ℕ) : ℚ) := by exact_mod_cast hLT
    have hweight : ws[i.val] = integerExpNegative x (T^2+1) r := by
      simp [ws, gaussianWeights, x]
    rw [hweight]
    unfold gaussW
    rw [show -(((e i : ℤ) : ℝ)^2) / (2*(σ : ℝ)^2) = -(x : ℝ) by rw [hReal]; ring]
    exact integerExpNegative_scaled_error x (T^2+1) r (by omega) h0 hx
  have hCore := discreteGaussian_finite_seed_event_error (R:=R) (σ : ℝ) (by linarith)
    T hTR ws e he (gaussianIndex_range σ T r) ((2 : ℝ)^r) (2 * ((2 : ℝ)⁻¹)^r)
    hC (by positivity) (by exact_mod_cast hw) hApp S
  change |(((PMF.uniformOfFintype (Fin R)).map
    (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
    ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤ _ at hCore
  refine hCore.trans_eq ?_
  change ((gaussianWeights σ T r).sum : ℝ)/R + 2*((gaussianWeights σ T r).length : ℝ)*
    (2*((2 : ℝ)⁻¹)^r) + 4*((2 : ℝ)⁻¹)^T = _
  rw [gaussianWeights_len]
  push_cast
  ring

private theorem wordValue_lt_pow (w : List Bool) : Word.value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;>
      simp only [Word.value_cons, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ] <;>
      omega

private def wordSeedToFin (b : ℕ) (x : Fin b → Bool) : Fin (2^b) :=
  ⟨Word.value (List.ofFn x), by simpa using wordValue_lt_pow (List.ofFn x)⟩

noncomputable def wordSeedEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  Equiv.ofBijective (wordSeedToFin b) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y h
      have hval : Word.value (List.ofFn x) = Word.value (List.ofFn y) := congrArg Fin.val h
      funext i
      have hi := congrArg (fun q : ℕ => q.testBit i.val) hval
      simpa [wordValue_testBit,i.isLt] using hi,
    by simp⟩

/-- The finite-seed Gaussian error for the mission's exact distribution of b
independent fair bits. The implementation is the one verified above. -/
theorem scalarGaussianOffset_uniformDist_error
    (σ T r b : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((AvgPHETH.uniformDist b).map
        (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
          4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let f : Fin (2^b) → ℤ := fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T
  have hUniform := map_uniformOfFintype_equiv (wordSeedEquiv b)
  have hmap : (AvgPHETH.uniformDist b).map
      (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T) =
        (PMF.uniformOfFintype (Fin (2^b))).map f := by
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp, ← hUniform, PMF.map_comp]
    rfl
  rw [hmap]
  simpa [f] using scalarGaussianOffset_event_error (R:=2^b) σ T r hσ hT S

theorem gaussianWeights_sum_le (σ T r : ℕ) :
    (gaussianWeights σ T r).sum ≤ (2*T+1)*2^r := by
  have h : ∀ l : List ℕ, (∀ k ∈ l, k ≤ 2^r) → l.sum ≤ l.length*2^r := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a (List.mem_cons_self ..)
      have hs := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      omega
  rw [← gaussianWeights_len σ T r]
  apply h
  intro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact integerExpNegative_le_pow _ _ _

/-- Every ticket gives an integer within the selected finite Gaussian alphabet. -/
theorem scalarGaussianOffset_short (σ T r ticket : ℕ) :
    ((scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ)).natAbs ≤ T := by
  have hp : 0 < (gaussianWeights σ T r).sum :=
    (by positivity : 0 < (2 : ℕ)^r).trans_le (gaussianWeights_sum_ge σ T r)
  have hlt : scalarGaussianOffset σ T r ticket < (gaussianWeights σ T r).length :=
    weightedChoice_lt_length _ _ (Nat.mod_lt _ hp)
  have hh : (scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ) ∈
      Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) :=
    ⟨⟨_, hlt⟩,rfl⟩
  rwa [gaussianIndex_range] at hh

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

/-- Event probabilities under either law are at most the corresponding
probabilities under the other law plus the stated additive error. -/
def EventApprox {α : Type} (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε ∧
    q.toOuterMeasure S ≤ p.toOuterMeasure S + ε

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail

/-- A bounded event error entails the corresponding error for any one
outcome of a randomized test. -/
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1

/-- Run time-indexed transition kernels, feeding the sampled state of each
step to the next kernel. -/
noncomputable def runKernels {α : Type} (initial : PMF α) (step : ℕ → α → PMF α) : ℕ → PMF α
  | 0 => initial
  | n+1 => (runKernels initial step n).bind (step n)

/-- Adaptive finite experiments accumulate the sum of their per-step
uniform approximation errors. -/
theorem runKernels_bound {α : Type} {p q : PMF α} (f g : ℕ → α → PMF α)
    (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) (h₀ : EventApprox p q δ)
    (h : ∀ n x, EventApprox (f n x) (g n x) (ε n)) (n : ℕ) :
    EventApprox (runKernels p f n) (runKernels q g n)
      (δ + ∑ i ∈ Finset.range n, ε i) := by
  induction n with
  | zero => simpa [runKernels] using h₀
  | succ n ih =>
    simpa only [runKernels, Finset.sum_range_succ, ← add_assoc] using ih.bind (h n)

end EventApprox
end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open scoped ENNReal

private def finZmodEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun x := (x.val : ZMod q)
  invFun y := ⟨y.val,ZMod.val_lt y⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv y := ZMod.natCast_zmod_val y

/-- The scalar uniform-residue sampler consumes a single fixed-length coin block. -/
def scalarResidue (q : ℕ) (w : Str) : ZMod q :=
  (Word.value w % q : ZMod q)

theorem scalarResidue_fair_event_approx (q b : ℕ) [NeZero q] :
    EventApprox ((AvgPHETH.uniformDist b).map (scalarResidue q)) (uniformZq q)
      (ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^b)) := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let modLaw := (PMF.uniformOfFintype (Fin (2^b))).map
    (residueOfFin (q:=q) (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hMod : EventApprox modLaw (PMF.uniformOfFintype (Fin q)) (ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^b)) := by
    apply EventApprox.ofReal_error (by positivity)
    intro S
    simpa [modLaw] using (uniform_mod_event_error (R:=2^b) (q:=q) S)
  have hImage := hMod.map (finZmodEquiv q)
  have hF :
      (AvgPHETH.uniformDist b).map (scalarResidue q) = modLaw.map (finZmodEquiv q) := by
    have ho := map_uniformOfFintype_equiv (wordSeedEquiv b)
    unfold AvgPHETH.uniformDist modLaw
    rw [PMF.map_comp, PMF.map_comp, ← ho, PMF.map_comp]
    rfl
  rw [hF, uniformZq_is_uniform, ← map_uniformOfFintype_equiv (finZmodEquiv q)]
  exact hImage

/-- The scalar Gaussian sampler after modular reduction. -/
def scalarErrorResidue (q σ T r : ℕ) (w : Str) : ZMod q :=
  (((scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ)) : ZMod q)

theorem scalarErrorResidue_fair_event_approx (q σ T r b : ℕ)
    (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) :
    EventApprox ((AvgPHETH.uniformDist b).map (scalarErrorResidue q σ T r))
      (dGaussZq q σ)
      (ENNReal.ofReal (((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
        4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T)) := by
  have h := EventApprox.ofReal_error (by positivity) (scalarGaussianOffset_uniformDist_error σ T r b hσ hT)
  unfold dGaussZq scalarErrorResidue
  rw [← show ((fun z : ℤ => (z : ZMod q)) ∘
      (fun w : Str => (scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ))) =
        (fun w => (((scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ)) : ZMod q)) by funext w; simp [Function.comp_def, Int.cast_sub],
    ← PMF.map_comp]
  exact h.map _

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

/-- The exact real-sample arithmetic, stated separately from the sampler
implementations for the matrix, secret, and error vector. -/
noncomputable def lweRealFromMarginals {q n m : ℕ}
    (matrixSource : PMF (Matrix (Fin n) (Fin m) (ZMod q)))
    (secretSource : PMF (Fin n → ZMod q)) (errorSource : PMF (Fin m → ZMod q)) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) :=
  matrixSource.bind fun A =>
    secretSource.bind fun s =>
      errorSource.map fun e => (A, fun j => (∑ i, s i * A i j) + e j)

/-- Sampling each residue of the public matrix and secret to error ε, and
each error coordinate to error η, approximates the exact real LWE law to
$(nm+n)ε+mη$. -/
theorem lweReal_approx_of_scalar {q n m : ℕ} (σ : ℝ) (U E : PMF (ZMod q))
    (ε η : ℝ≥0∞) (hU : EventApprox U (uniformZq q) ε)
    (hE : EventApprox E (dGaussZq q σ) η) :
    EventApprox
      (lweRealFromMarginals ((iidVec (iidVec U m) n).map Matrix.of) (iidVec U n) (iidVec E m))
      (lweSample q n m σ true)
      (((n*m+n : ℕ) : ℝ≥0∞)*ε+(m : ℝ≥0∞)*η) := by
  have hA := ((hU.iidVec_bound m).iidVec_bound n).map
    (Matrix.of : (Fin n → Fin m → ZMod q) → Matrix (Fin n) (Fin m) (ZMod q))
  have hS := hU.iidVec_bound n
  have hZ := hE.iidVec_bound m
  unfold lweRealFromMarginals lweSample uniformMat
  simp only [if_true, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hh := hA.bind (fun A => hS.bind
    (fun s => hZ.map (fun e => (A, fun j => (∑ i, s i * A i j) + e j))))
  simpa only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, add_assoc] using hh

/-- An inversion test executed on an approximately sampled real challenge
is bounded by its exact distinguishing advantage plus the approximation
error and its false-world success probability. -/
theorem inversion_test_le_advantage {α : Type} (candidate real random : PMF α)
    (test : α → PMF Bool) (ε η : ℝ) (hε : 0 ≤ ε)
    (hApprox : EventApprox candidate real (ENNReal.ofReal ε))
    (hFalse : ((random.bind test) true).toReal ≤ η) :
    ((candidate.bind test) true).toReal ≤
      |((real.bind test) true).toReal - ((random.bind test) true).toReal| + (ε+η) := by
  have hbound := hApprox.bind_point test true
  have hr := (real.bind test).apply_ne_top true
  have hc := (candidate.bind test).apply_ne_top true
  have ht := (ENNReal.toReal_le_toReal hc (ENNReal.add_ne_top.mpr ⟨hr,ENNReal.ofReal_ne_top⟩)).2 hbound
  rw [ENNReal.toReal_add hr ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at ht
  have he := le_abs_self (((real.bind test) true).toReal - ((random.bind test) true).toReal)
  linarith

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal BigOperators

private theorem uniform_split_three {α : Type} (a b c : ℕ) (f : Str → Str → Str → α) :
    (AvgPHETH.uniformDist (a+b+c)).map (fun w =>
      f (w.take a) ((w.drop a).take b) ((w.drop a).drop b)) =
      (AvgPHETH.uniformDist a).bind fun xs =>
        (AvgPHETH.uniformDist b).bind fun ys =>
          (AvgPHETH.uniformDist c).map (f xs ys) := by
  have bind_support {β γ : Type} (p : PMF β) {g h : β → PMF γ}
      (hh : ∀ x ∈ p.support, g x = h x) : p.bind g = p.bind h := by
    ext z
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro x
    by_cases hx : x ∈ p.support
    · rw [hh x hx]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul]
  rw [Nat.add_assoc, ← uniformDist_append, PMF.map_bind]
  apply bind_support
  intro xs hx
  have hL := uniformDist_support_length a hx
  rw [PMF.map_comp]
  have he :
      (fun w => f (w.take a) ((w.drop a).take b) ((w.drop a).drop b)) ∘ (xs ++ ·) =
        fun rest => f xs (rest.take b) (rest.drop b) := by
    funext rest
    simp only [Function.comp_apply, List.take_left' hL, List.drop_left' hL]
  rw [he, ← uniformDist_append, PMF.map_bind]
  apply bind_support
  intro ys hy
  have hR := uniformDist_support_length b hy
  rw [PMF.map_comp]
  congr 1
  funext zs
  simp only [Function.comp_apply, List.take_left' hR, List.drop_left' hR]

/-- A deterministic fixed-slot LWE sampler. The first slots give public
matrix entries, the next slots give secret residues, and the last slots give
finite-coin Gaussian errors. All output matrices and vectors use the
mission's dimensions. -/
noncomputable def lweFixedSlotSample (q n m σ T r bU bE : ℕ) (w : Str) :
    Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) :=
  let aBits := bU*m*n
  let sBits := bU*n
  let A := Matrix.of
    (sampleFairChunks (sampleFairChunks (scalarResidue q) bU m) (bU*m) n (w.take aBits))
  let s := sampleFairChunks (scalarResidue q) bU n ((w.drop aBits).take sBits)
  let e := sampleFairChunks (scalarErrorResidue q σ T r) bE m ((w.drop aBits).drop sBits)
  (A, fun j => (∑ i, s i * A i j) + e j)

theorem lweFixedSlotSample_law (q n m σ T r bU bE : ℕ) :
    ((AvgPHETH.uniformDist (bU*m*n + bU*n + bE*m)).map (lweFixedSlotSample q n m σ T r bU bE)) =
      lweRealFromMarginals
        ((iidVec (iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) m) n).map Matrix.of)
        (iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) n)
        (iidVec ((AvgPHETH.uniformDist bE).map (scalarErrorResidue q σ T r)) m) := by
  let M : Str → Matrix (Fin n) (Fin m) (ZMod q) := fun w => Matrix.of
    (sampleFairChunks (sampleFairChunks (scalarResidue q) bU m) (bU*m) n w)
  let V : Str → (Fin n → ZMod q) := sampleFairChunks (scalarResidue q) bU n
  let W : Str → (Fin m → ZMod q) := sampleFairChunks (scalarErrorResidue q σ T r) bE m
  change ((AvgPHETH.uniformDist (bU*m*n + bU*n + bE*m)).map
    (fun w => (M (w.take (bU*m*n)), fun j =>
      (∑ i, V ((w.drop (bU*m*n)).take (bU*n)) i * M (w.take (bU*m*n)) i j) +
        W ((w.drop (bU*m*n)).drop (bU*n)) j))) = _
  rw [uniform_split_three (bU*m*n) (bU*n) (bE*m)
    (fun a s e => (M a, fun j => (∑ i, V s i * M a i j) + W e j))]
  have hM :
      (AvgPHETH.uniformDist (bU*m*n)).map M =
        (iidVec (iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) m) n).map Matrix.of := by
    change (AvgPHETH.uniformDist (bU*m*n)).map (Matrix.of ∘
      sampleFairChunks (sampleFairChunks (scalarResidue q) bU m) (bU*m) n) = _
    rw [← PMF.map_comp, sampleFairChunks_law, sampleFairChunks_law]
  have hV : (AvgPHETH.uniformDist (bU*n)).map V =
      iidVec ((AvgPHETH.uniformDist bU).map (scalarResidue q)) n := sampleFairChunks_law _ _ _
  have hW : (AvgPHETH.uniformDist (bE*m)).map W =
      iidVec ((AvgPHETH.uniformDist bE).map (scalarErrorResidue q σ T r)) m :=
    sampleFairChunks_law _ _ _
  unfold lweRealFromMarginals
  rw [← hM, ← hV, ← hW]
  simp [PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- The end-to-end distribution of the deterministic fair-coin LWE sampler
approximates the exact real challenge with the sum of coordinate errors. -/
theorem lweFixedSlotSample_approx {q n m σ T r bU bE : ℕ} [NeZero q]
    (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) :
    EventApprox
      ((AvgPHETH.uniformDist (bU*m*n + bU*n + bE*m)).map
        (lweFixedSlotSample q n m σ T r bU bE))
      (lweSample q n m σ true)
      (((n*m+n : ℕ) : ℝ≥0∞)*ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^bU) +
        (m : ℝ≥0∞)*ENNReal.ofReal (((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^bE +
        4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T)) := by
  rw [lweFixedSlotSample_law]
  exact lweReal_approx_of_scalar σ _ _ _ _ (scalarResidue_fair_event_approx q bU)
    (scalarErrorResidue_fair_event_approx q σ T r bE hσ hT)

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open scoped BigOperators

/-- View a fixed-width slot of a shared fair tape by its index. -/
def readSlot (b : ℕ) (w : Str) (i : ℕ) : Str := (w.drop (i*b)).take b

theorem sampleFairChunks_apply {α : Type} (f : Str → α) (b m : ℕ) (w : Str) (i : Fin m) :
    sampleFairChunks f b m w i = f (readSlot b w i.val) := by
  induction m generalizing w with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sampleFairChunks,readSlot]
    · rw [sampleFairChunks, Fin.cons_succ, ih]
      unfold readSlot
      rw [List.drop_drop]
      have hi : b + j.val*b = j.succ.val*b := by simp [Fin.val_succ, Nat.add_mul, Nat.add_comm]
      rw [hi]

private theorem drop_take_chunk {α : Type} (w : List α) (start width cap : ℕ)
    (h : start+width ≤ cap) :
    (((w.take cap).drop start).take width) = (w.drop start).take width := by
  rw [List.drop_take, List.take_take]
  congr 2
  omega

private theorem index_slot_matrix (q n m b : ℕ) (w : Str) (i : Fin n) (j : Fin m) :
    (sampleFairChunks (sampleFairChunks (scalarResidue q) b m) (b*m) n (w.take (b*m*n)) i) j =
      scalarResidue q (readSlot b w (i.val*m+j.val)) := by
  rw [sampleFairChunks_apply, sampleFairChunks_apply]
  unfold readSlot
  have hj := Nat.mul_le_mul_right b j.isLt
  rw [Nat.succ_mul] at hj
  have hi := Nat.mul_le_mul_right (b*m) i.isLt
  rw [Nat.succ_mul] at hi
  rw [drop_take_chunk _ (j.val*b) b (b*m) (by rwa [Nat.mul_comm m b] at hj),
    List.drop_drop]
  have hb : i.val*(b*m)+j.val*b+b ≤ b*m*n := by
    have hm : j.val*b+b ≤ b*m := by simpa [Nat.mul_comm] using hj
    calc
      _ ≤ i.val*(b*m)+(b*m) := by omega
      _ ≤ _ := by simpa [Nat.mul_comm] using hi
  rw [drop_take_chunk _ _ _ _ hb]
  congr 3
  ring

private theorem index_slot_secret (q n m b : ℕ) (w : Str) (i : Fin n) :
    sampleFairChunks (scalarResidue q) b n ((w.drop (b*m*n)).take (b*n)) i =
      scalarResidue q (readSlot b w (n*m+i.val)) := by
  rw [sampleFairChunks_apply]
  unfold readSlot
  have hi := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at hi
  rw [drop_take_chunk _ _ _ _ (by simpa [Nat.mul_comm] using hi), List.drop_drop]
  congr 3
  ring

private theorem index_slot_error (q n m σ T r b : ℕ) (w : Str) (i : Fin m) :
    sampleFairChunks (scalarErrorResidue q σ T r) b m ((w.drop (b*m*n)).drop (b*n)) i =
      scalarErrorResidue q σ T r (readSlot b w (n*m+n+i.val)) := by
  rw [sampleFairChunks_apply]
  unfold readSlot
  simp only [List.drop_drop]
  congr 3
  ring

/-- The sample expressed using arbitrary access to its disjoint fixed-width
slots. This is an implementation-oriented form of the same pure sample. -/
noncomputable def indexedLWESample (q n m σ T r b : ℕ) (w : Str) :
    Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) :=
  let A := Matrix.of fun i j => scalarResidue q (readSlot b w (i.val*m+j.val))
  let s := fun i : Fin n => scalarResidue q (readSlot b w (n*m+i.val))
  let e := fun j : Fin m => scalarErrorResidue q σ T r (readSlot b w (n*m+n+j.val))
  (A, fun j => (∑ i, s i * A i j) + e j)

theorem lweFixedSlotSample_eq_indexed (q n m σ T r b : ℕ) (w : Str) :
    lweFixedSlotSample q n m σ T r b b w = indexedLWESample q n m σ T r b w := by
  dsimp only [lweFixedSlotSample, indexedLWESample]
  congr 1
  · ext i j
    exact index_slot_matrix q n m b w i j
  · funext j
    simp only [Matrix.of_apply, index_slot_matrix, index_slot_secret, index_slot_error]

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice
namespace GadgetMatrixMachine

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.Complexity

abbrev Grid α := α × Str × Str

/-- Map a function across a rectangular grid whose dimensions are given as
lengths of two lists. -/
def cells {α β : Type} (f : (Grid α × ℕ) × ℕ → β) (x : Grid α) : List (List β) :=
  (List.range x.2.1.length).map fun i =>
    (List.range x.2.2.length).map fun j => f ((x, i), j)

theorem poly_cells {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : (Grid α × ℕ) × ℕ → β} (hf : Poly f) : Poly (cells f) := by
  unfold cells
  apply Poly.list_map
  · apply Poly.list_map
    · exact hf
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

private def widthClock (q : ℕ) : Str := (q - 1).bits

private theorem widthClock_length (q : ℕ) : (widthClock q).length = Nat.clog 2 q := by
  simp [widthClock, Nat.size_eq_bits_len, clog_two_eq_size_pred]

private theorem poly_widthClock : Poly widthClock := by
  unfold widthClock
  exact Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop)

/-- Generate the indicated power of two when its position fits in the modulus
width. The input is binary and the output is capped by that width. -/
private def positionPower (p : ℕ × ℕ) : ℕ :=
  Word.value ((List.range (widthClock p.1).length).map (fun i => decide (i = p.2)))

private theorem poly_positionPower : Poly positionPower := by
  have hw : Poly (fun x : ℕ × ℕ => widthClock x.1) :=
    Poly.comp (f := widthClock) poly_widthClock Poly.fst
  have hidx : Poly (fun x : ℕ × ℕ => List.range (widthClock x.1).length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices hw
  have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.2)) := by fun_prop
  exact Poly.comp (f := Word.value) poly_wordValue (Poly.list_map hbit hidx)

private theorem positionPower_eq {q t : ℕ} (ht : t < Nat.clog 2 q) :
    positionPower (q,t) = 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (Word.value ((List.range (widthClock q).length).map (fun k => decide (k = t)))).testBit i = _
  rw [wordValue_testBit, widthClock_length, Nat.testBit_two_pow]
  by_cases hi : i < Nat.clog 2 q
  · simp [hi, eq_comm]
  · simp [hi, show t ≠ i by omega]

attribute [local fun_prop] poly_clog_two poly_div poly_positionPower poly_testBit

private def gadgetCell (x : (Grid ℕ × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1
  if x.2 < k * x.1.1.2.1.length ∧ x.2 / k = x.1.2 then
    positionPower (x.1.1.1, x.2 % k)
  else 0

private theorem poly_gadgetCell : Poly gadgetCell := by
  unfold gadgetCell
  let k : (Grid ℕ × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.2) := by fun_prop
  have hcol : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.2) := Poly.snd
  have hdiv : Poly (fun x => x.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hcol hk)
  have hmod : Poly (fun x => x.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hcol hk)
  have hbound : Poly (fun x => k x * x.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hcondition := Poly.comp (f := fun x : Bool × Bool => x.1 && x.2) Poly.bool_and
    (Poly.pair (Poly.nat_lt_comp hcol hbound) (Poly.nat_eq_comp hdiv hrow))
  have hpow := Poly.comp (f := positionPower) poly_positionPower
    (Poly.pair (show Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) by fun_prop) hmod)
  simpa using (Poly.ite_prop (p := fun x => x.2 < k x * x.1.1.2.1.length ∧ x.2 / k x = x.1.2)
    (by simpa using hcondition) hpow (OAI.MetricKMedian.Binary.Automatic.Poly.const (0 : ℕ)))

/-- Generate the gadget matrix by rows in its canonical residue representation. -/
def gadgetRows : Grid ℕ → List (List ℕ) := cells gadgetCell

theorem poly_gadgetRows : Poly gadgetRows := poly_cells poly_gadgetCell

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem gadgetRows_eq {q n m : ℕ} [NeZero q] (rs cs : Str)
    (hrs : rs.length = n) (hcs : cs.length = m) :
    gadgetRows (q,rs,cs) =
      List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin m => (gadget q n m i j).val)) := by
  unfold gadgetRows cells
  simp only [hrs, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold gadgetCell gadget
  change (if j.val < Nat.clog 2 q * rs.length ∧ j.val / Nat.clog 2 q = i.val then
    positionPower (q, j.val % Nat.clog 2 q) else 0) =
      (if j.val < Nat.clog 2 q * n ∧ j.val / Nat.clog 2 q = i.val
        then (2 : ZMod q) ^ (j.val % Nat.clog 2 q) else 0).val
  rw [hrs]
  split
  · rename_i h
    have hk : 0 < Nat.clog 2 q := by
      have hpos := h.1
      by_contra hz
      have hz' : Nat.clog 2 q = 0 := by omega
      simp [hz'] at hpos
    have ht := Nat.mod_lt j.val hk
    rw [positionPower_eq ht]
    have hcast : (2 : ZMod q) ^ (j.val % Nat.clog 2 q) =
        ((2 ^ (j.val % Nat.clog 2 q) : ℕ) : ZMod q) := by simp
    rw [hcast, ZMod.val_natCast_of_lt (Nat.pow_lt_of_lt_clog ht)]
  · simp

abbrev NativeMatrix := List (List ℕ)

def entry (p : NativeMatrix × ℕ × ℕ) : ℕ :=
  ((p.1[p.2.1]?).getD [])[p.2.2]?.getD 0

theorem poly_entry : Poly entry := by
  unfold entry
  exact Poly.list_getD_comp 0
    (Poly.list_getD_comp [] (by fun_prop) (by fun_prop)) (by fun_prop)

abbrev InvInput := Grid (ℕ × Str × NativeMatrix)

private def inverseCell (x : (InvInput × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1.1
  if x.1.2 < k * x.1.1.1.2.1.length then
    if (entry (x.1.1.1.2.2, x.1.2 / k, x.2)).testBit (x.1.2 % k) then 1 else 0
  else 0

private theorem poly_inverseCell : Poly inverseCell := by
  unfold inverseCell
  let k : (InvInput × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (InvInput × ℕ) × ℕ => x.1.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (InvInput × ℕ) × ℕ => x.1.2) := by fun_prop
  have hdiv : Poly (fun x => x.1.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hrow hk)
  have hmod : Poly (fun x => x.1.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hrow hk)
  have hbound : Poly (fun x => k x * x.1.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hentry : Poly (fun x => entry (x.1.1.1.2.2, x.1.2 / k x, x.2)) :=
    Poly.comp (f := entry) poly_entry (Poly.pair (by fun_prop) (Poly.pair hdiv Poly.snd))
  have hbit : Poly (fun x => (entry (x.1.1.1.2.2, x.1.2 / k x, x.2)).testBit (x.1.2 % k x)) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1.testBit p.2) poly_testBit (Poly.pair hentry hmod)
  have hz := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (0 : ℕ)
  have ho := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (1 : ℕ)
  simpa using Poly.ite_prop (Poly.nat_lt_comp hrow hbound) (Poly.ite hbit ho hz) hz

/-- Compute gadget-digit decompositions in the canonical residue representation. -/
def inverseRows : InvInput → NativeMatrix := cells inverseCell

theorem poly_inverseRows : Poly inverseRows := poly_cells poly_inverseCell

theorem inverseRows_eq {q n m c : ℕ} (hq : 1 < q) (A : Matrix (Fin n) (Fin c) (ZMod q))
    (ns ms cs : Str) (hns : ns.length = n) (hms : ms.length = m) (hcs : cs.length = c) :
    inverseRows ((q, ns, List.ofFn (fun i : Fin n => List.ofFn fun j : Fin c => (A i j).val)), ms, cs) =
      List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin c => (gadgetInv q n m A i j).val)) := by
  letI : Fact (1 < q) := ⟨hq⟩
  unfold inverseRows cells
  simp only [hms, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold inverseCell gadgetInv
  simp only [hns, Matrix.of_apply]
  split
  · rename_i h
    have hi : i.val / Nat.clog 2 q < n := Nat.div_lt_of_lt_mul h
    simp only [entry, List.getElem?_ofFn, hi, j.isLt, dite_true, Option.getD_some]
    split <;> simp [ZMod.val_one]
  · simp

end GadgetMatrixMachine
end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

private def dotStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (x.1.1, if x.1.1 = 0 then 0 else (x.1.2 + x.2.1 * x.2.2) % x.1.1)

private theorem dotStep_le (b a : ℕ × ℕ) : (dotStep (b, a)).2 ≤ b.1 := by
  unfold dotStep
  split
  · omega
  · exact (Nat.mod_lt _ (by omega)).le

private theorem dotFold_invariant (xs : List (ℕ × ℕ)) (b : ℕ × ℕ) :
    let r := xs.foldl (fun b a => dotStep (b, a)) b
    r.1 = b.1 ∧ r.2 ≤ max b.1 b.2 := by
  induction xs generalizing b with
  | nil => exact ⟨rfl, le_max_right _ _⟩
  | cons a xs ih =>
    change
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).1 = b.1 ∧
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).2 ≤ max b.1 b.2
    refine ⟨(ih (dotStep (b, a))).1, ((ih (dotStep (b, a))).2).trans ?_⟩
    exact max_le (le_max_left _ _) ((dotStep_le b a).trans (le_max_left _ _))

/-- Evaluate a dot product while reducing each partial sum modulo the modulus.
The total machine returns zero when the modulus is zero. -/
def modularDot (x : ℕ × List (ℕ × ℕ)) : ℕ :=
  (x.2.foldl (fun b a => dotStep (b, a)) (x.1, 0)).2

/-- Row-by-column modular multiplication has a uniform binary polynomial-time implementation. -/
theorem poly_modularDot : Poly modularDot := by
  have hstep : Poly dotStep := by
    unfold dotStep
    fun_prop
  have hfold : Poly (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      p.1.foldl (fun b a => dotStep (b, a)) p.2) := by
    refine ⟨hstep.program.listFold (0,0) (2 * Polynomial.X) ?_⟩
    intro as b pre suf _
    let r := pre.foldl (fun b a => dotStep (b, a)) b
    obtain ⟨hrq, hra⟩ := dotFold_invariant pre b
    change r.1 = b.1 at hrq
    change r.2 ≤ max b.1 b.2 at hra
    have hlength :
        r.2.bits.length ≤ b.1.bits.length + b.2.bits.length := by
      cases le_total b.1 b.2 with
      | inl h =>
        rw [max_eq_right h] at hra
        have hl : r.2.bits.length ≤ b.2.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
      | inr h =>
        rw [max_eq_left h] at hra
        have hl : r.2.bits.length ≤ b.1.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
    change (encodePair Nat.bits Nat.bits r).length ≤
      (2 * Polynomial.X : Polynomial ℕ).eval
        (encodePair (encodeList (encodePair Nat.bits Nat.bits))
          (encodePair Nat.bits Nat.bits) (as, b)).length
    simp only [encodePair_length, hrq, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hin : Poly (fun x : ℕ × List (ℕ × ℕ) => (x.2, (x.1, (0 : ℕ)))) := by
    fun_prop
  unfold modularDot
  exact Poly.comp Poly.snd (Poly.comp hfold hin)

private theorem dotFold_eq {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q))
    (acc : ZMod q) :
    ((xs.map (fun p => (p.1.val, p.2.val))).foldl (fun b a => dotStep (b, a))
        (q, acc.val)).2 =
      (xs.foldl (fun b a => b + a.1 * a.2) acc).val := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih =>
    have hstep : dotStep ((q, acc.val), (p.1.val, p.2.val)) =
        (q, (acc + p.1 * p.2).val) := by
      simp [dotStep, NeZero.ne q, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]
    simp only [List.map_cons, List.foldl_cons, hstep, ih]

/-- Decoding residues after a modular dot product agrees with taking the
canonical representative of the dot product in the finite ring. -/
theorem modularDot_val {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q)) :
    modularDot (q, xs.map (fun p => (p.1.val, p.2.val))) =
      (xs.foldl (fun b (a : ZMod q × ZMod q) => b + a.1 * a.2) 0).val := by
  simpa [modularDot] using dotFold_eq xs 0

end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

/-- Entries of a matrix product, with the left matrix supplied by rows and
the right matrix supplied by columns. The modulus is binary. -/
def modularMatrixMul (x : ℕ × List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
  x.2.1.map fun a => x.2.2.map fun b => modularDot (x.1, a.zip b)

/-- The binary row/column matrix product compiles to a polynomial-time machine. -/
theorem poly_modularMatrixMul : Poly modularMatrixMul := by
  unfold modularMatrixMul
  apply Poly.list_map _ (by fun_prop)
  apply Poly.list_map _ (by fun_prop)
  apply Poly.comp poly_modularDot
  fun_prop

private theorem zip_ofFn {α β : Type} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem <;> simp

private theorem foldl_prod_sum {q n : ℕ} (f : Fin n → ZMod q × ZMod q) :
    (List.ofFn f).foldl (fun b a => b + a.1 * a.2) 0 = ∑ i, (f i).1 * (f i).2 := by
  let g : ZMod q × ZMod q → ZMod q := fun a => a.1 * a.2
  change (List.ofFn f).foldl (fun b a => b + g a) 0 = _
  rw [← List.foldl_map (f := g), ← List.sum_eq_foldl, List.map_ofFn]
  exact Fin.sum_ofFn _

/-- The binary row/column program agrees with finite-ring matrix multiplication. -/
theorem modularMatrixMul_val {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q)) :
    modularMatrixMul
        (q, List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin b => (A i j).val)),
            List.ofFn (fun j : Fin c => List.ofFn (fun i : Fin b => (B i j).val))) =
      List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin c => ((A * B) i j).val)) := by
  simp only [modularMatrixMul, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [zip_ofFn]
  have hl : (List.ofFn fun k : Fin b => ((A i k).val, (B k j).val)) =
      (List.ofFn fun k : Fin b => (A i k, B k j)).map (fun z => (z.1.val, z.2.val)) := by
    rw [List.map_ofFn]
    rfl
  rw [hl, modularDot_val, foldl_prod_sum]
  rfl

end PPSLattice

end

section

set_option autoImplicit false

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open scoped BigOperators

namespace PPSLattice
namespace NativeNandMachine

/-- Make the columns of a row-encoded matrix explicit. -/
def columns (p : Grid NativeMatrix) : NativeMatrix :=
  cells (fun x => entry (x.1.1.1, x.2, x.1.2)) p

theorem poly_columns : Poly columns := by
  unfold columns
  exact poly_cells (Poly.comp (f := entry)
    (g := fun x : (Grid NativeMatrix × ℕ) × ℕ => (x.1.1.1, x.2, x.1.2))
    poly_entry (by fun_prop))

/-- The representative of a finite-ring matrix entry in row order. -/
def matRows {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) : NativeMatrix :=
  List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem matRows_entry {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) (i : Fin a) (j : Fin b) :
    entry (matRows A, i.val, j.val) = (A i j).val := by
  simp [entry, matRows, i.isLt, j.isLt]

theorem columns_eq {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    columns (matRows A, bs, as) = matRows A.transpose := by
  unfold columns cells matRows
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  exact matRows_entry A j i

abbrev PairOfMatrices := Grid (ℕ × NativeMatrix × NativeMatrix)

def getOperands (x : (PairOfMatrices × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  (x.1.1.1.1, entry (x.1.1.1.2.1, x.1.2, x.2),
    entry (x.1.1.1.2.2, x.1.2, x.2))

attribute [local fun_prop] poly_entry

private theorem poly_getOperands : Poly getOperands := by
  unfold getOperands
  fun_prop

/-- Pointwise matrix addition, reduced modulo the given nonzero modulus. -/
def add (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.2.2) % a.1) p

/-- Pointwise matrix subtraction with canonical residue inputs. -/
def sub (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.1 - a.2.2) % a.1) p

theorem poly_add : Poly add := by
  unfold add
  apply poly_cells
  refine Poly.comp (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_add

theorem poly_sub : Poly sub := by
  unfold sub
  apply poly_cells
  refine Poly.comp
    (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.1 - x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_sub

private theorem cast_modular_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    (a.val + q - b.val) % q = (a - b).val := by
  have hle : b.val ≤ a.val + q := by
    have hb := ZMod.val_lt b
    omega
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero]

theorem add_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    add ((q, matRows A, matRows B), as, bs) = matRows (A + B) := by
  unfold add cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, ZMod.val_add]

theorem sub_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    sub ((q, matRows A, matRows B), as, bs) = matRows (A - B) := by
  unfold sub cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, cast_modular_sub]

/-- Clocks for the image rows, gadget width, and expanded input rows. -/
abbrev GateEnv := ℕ × Str × Str × Str
abbrev Wire := NativeMatrix × NativeMatrix × Bool
abbrev State := GateEnv × List Wire

def zeroRows (d : Grid Unit) : NativeMatrix := cells (fun _ => 0) d

theorem poly_zeroRows : Poly zeroRows := by
  unfold zeroRows
  apply poly_cells
  fun_prop

def fallback (env : GateEnv) : Wire :=
  (zeroRows ((), env.2.1, env.2.2.1), zeroRows ((), env.2.2.2, env.2.2.1), false)

attribute [local fun_prop] poly_zeroRows poly_columns poly_add poly_sub poly_gadgetRows
  poly_inverseRows poly_modularMatrixMul

theorem poly_fallback : Poly fallback := by
  unfold fallback
  fun_prop

attribute [local fun_prop] poly_fallback

def nand (p : GateEnv × Wire × Wire) : Wire :=
  let q := p.1.1
  let rows := p.1.2.1
  let cols := p.1.2.2.1
  let expanded := p.1.2.2.2
  let L := p.2.1
  let R := p.2.2
  let G := gadgetRows (q, rows, cols)
  let D := columns (inverseRows ((q, rows, R.1), cols, cols), cols, cols)
  let BH := modularMatrixMul (q, L.1, D)
  let HH := modularMatrixMul (q, L.2.1, D)
  let Z := zeroRows ((), expanded, cols)
  let Hright := if L.2.2 then R.2.1 else Z
  (sub ((q, G, BH), rows, cols), sub ((q, Z, add ((q, HH, Hright), expanded, cols)), expanded, cols),
    !(L.2.2 && R.2.2))

theorem poly_nand : Poly nand := by
  unfold nand
  dsimp
  fun_prop

theorem zeroRows_eq {q a b : ℕ} (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    zeroRows ((), as, bs) = matRows (0 : Matrix (Fin a) (Fin b) (ZMod q)) := by
  unfold zeroRows cells matRows
  simp [ha, hb]

theorem mul_eq {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q))
    (bs cs : Str) (hb : bs.length = b) (hc : cs.length = c) :
    modularMatrixMul (q, matRows A, columns (matRows B, cs, bs)) = matRows (A * B) := by
  rw [columns_eq B bs cs hb hc]
  exact modularMatrixMul_val A B

def encodeWire {q n m ell : ℕ} (w : HomEvalNand.EvalWire q n m ell) : Wire :=
  (matRows w.image, matRows w.witness, w.value)

theorem nand_eq {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (l r : HomEvalNand.EvalWire q n m ell) (ns ms ws : Str)
    (hn : ns.length = n) (hm : ms.length = m) (hw : ws.length = ell * m) :
    nand ((q, ns, ms, ws), encodeWire l, encodeWire r) = encodeWire (l.nand r) := by
  let D := gadgetInv q n m r.image
  have hg : gadgetRows (q, ns, ms) = matRows (gadget q n m) :=
    gadgetRows_eq ns ms hn hm
  have hd : inverseRows ((q, ns, matRows r.image), ms, ms) = matRows D :=
    inverseRows_eq hq r.image ns ms ms hn hm hm
  have hz : zeroRows ((), ws, ms) = matRows (0 : Matrix (Fin (ell * m)) (Fin m) (ZMod q)) :=
    zeroRows_eq ws ms hw hm
  dsimp only [nand, encodeWire, HomEvalNand.EvalWire.nand, HomEvalNand.imageNand]
  rw [hg, hd, mul_eq l.image D ms ms hm hm, mul_eq l.witness D ms ms hm hm, hz]
  rw [sub_eq _ _ ns ms hn hm]
  cases l.value <;> simp [add_eq _ _ ws ms hw hm, sub_eq _ _ ws ms hw hm,
    D, sub_eq_add_neg, neg_add_rev, add_comm]

end NativeNandMachine
end PPSLattice

end

section

set_option autoImplicit false

namespace PPSLattice
namespace MatrixResidueCodec

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Request := ℕ × Str × Str × Str

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_take : Poly (fun x : Str × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_drop : Poly (fun x : Str × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop encodeBool false⟩

attribute [local fun_prop] poly_clog_two poly_take poly_drop poly_wordValue poly_residueBits

/-- Read a cell in the row-major fixed-width code. Requests carry the row and
column counts as lengths of unary clock lists. Missing bits read as zero. -/
def readCell (p : (Request × ℕ) × ℕ) : ℕ :=
  let width := Nat.clog 2 p.1.1.1
  let colCount := p.1.1.2.2.1.length
  let data := p.1.1.2.2.2
  let row := (data.drop (p.1.2 * (colCount * width))).take (colCount * width)
  Word.value ((row.drop (p.2 * width)).take width)

theorem poly_readCell : Poly readCell := by
  let width : (Request × ℕ) × ℕ → ℕ := fun p => Nat.clog 2 p.1.1.1
  let cols : (Request × ℕ) × ℕ → ℕ := fun p => p.1.1.2.2.1.length
  have hw : Poly width :=
    Poly.comp (f := Nat.clog 2) (g := fun p : (Request × ℕ) × ℕ => p.1.1.1)
      poly_clog_two (by fun_prop)
  have hc : Poly cols := by
    unfold cols
    fun_prop
  have hd : Poly (fun p : (Request × ℕ) × ℕ => p.1.1.2.2.2) := by fun_prop
  have hi : Poly (fun p : (Request × ℕ) × ℕ => p.1.2) := by fun_prop
  have hj : Poly (fun p : (Request × ℕ) × ℕ => p.2) := Poly.snd
  have hlen : Poly (fun p => cols p * width p) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hc hw)
  have hoff : Poly (fun p => p.1.2 * (cols p * width p)) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hi hlen)
  have hrow := Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take
    (Poly.pair (Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop (Poly.pair hd hoff)) hlen)
  have hcell := Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop
    (Poly.pair hrow (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hj hw)))
  exact Poly.comp (f := Word.value) poly_wordValue
    (Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take (Poly.pair hcell hw))

/-- Decode all cells, producing the residue matrix as a list of rows. -/
def decode (p : Request) : List (List ℕ) :=
  (List.range p.2.1.length).map fun i =>
    (List.range p.2.2.1.length).map fun j => readCell ((p, i), j)

theorem poly_decode : Poly decode := by
  unfold decode
  apply Poly.list_map
  · apply Poly.list_map
    · exact poly_readCell
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

/-- Encode a list of rows as a packed fixed-width bit string. -/
def encode (p : ℕ × List (List ℕ)) : Str :=
  p.2.flatMap fun row => row.flatMap fun x => AvoidPlast.fixedBits (Nat.clog 2 p.1) x

theorem poly_encode : Poly encode := by
  unfold encode
  apply Poly.list_flatMap
  · apply Poly.list_flatMap
    · exact Poly.comp (f := fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2)
        (g := fun x : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => (x.1.1.1, x.2))
        poly_residueBits (by fun_prop)
    · fun_prop
  · fun_prop

private theorem flatten_length_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = a * w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf, ih _ (fun _ => hf _)]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem flatten_read_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) (i : Fin a) :
    ((List.ofFn f).flatten.drop (i.val * w)).take w = f i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [← hf 0]
    · rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hf 0,
        List.drop_left, hf 0]
      exact ih _ (fun k => hf k.succ) j

private theorem length_fixedBits (w v : ℕ) : (AvoidPlast.fixedBits w v).length = w := by
  simp [AvoidPlast.fixedBits]

private theorem length_encVec (q b : ℕ) (v : Fin b → ZMod q) :
    (encVec q v).length = b * Nat.clog 2 q := by
  exact flatten_length_fixed _ _ (fun _ => length_fixedBits _ _)

theorem encode_matrix {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encode (q, List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val)) =
      encMat q A := by
  unfold encode encMat encVec
  simp [List.flatMap, List.map_ofFn, Function.comp_def]

theorem readCell_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (_hrs : rs.length = a) (hcs : cs.length = b) (i : Fin a) (j : Fin b) :
    readCell (((q,rs,cs,encMat q A), i.val), j.val) = (A i j).val := by
  simp only [readCell, hcs, encMat]
  rw [flatten_read_fixed (fun i : Fin a => encVec q (A i)) _ (fun _ => length_encVec q b _) i]
  unfold encVec
  rw [flatten_read_fixed (fun j : Fin b => AvoidPlast.fixedBits (Nat.clog 2 q) (A i j).val)
    _ (fun _ => length_fixedBits _ _) j]
  exact wordValue_fixedBits _ _ ((ZMod.val_lt _).trans_le (Nat.le_pow_clog (show 1 < 2 by decide) q))

/-- Decoding a packed matrix returns its canonical residue representatives. -/
theorem decode_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (hrs : rs.length = a) (hcs : cs.length = b) :
    decode (q, rs, cs, encMat q A) =
      List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val := by
  have hRange {α : Type} (n : ℕ) (f : ℕ → α) :
      (List.range n).map f = List.ofFn fun i : Fin n => f i := by
    apply List.ext_getElem <;> simp
  unfold decode
  simp only [hrs, hcs, hRange]
  congr 1
  funext i
  congr 1
  funext j
  exact readCell_matrix A rs cs hrs hcs i j

end MatrixResidueCodec
end PPSLattice

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice
namespace LWEPRG.NativeSampler

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open GadgetMatrixMachine


abbrev Plan := (ℕ × ℕ) × Str × Str × Str × Str × Str × Str
abbrev Input := Plan × Str

private def q (p : Plan) : ℕ := p.1.1
private def sigma (p : Plan) : ℕ := p.1.2
private def rows (p : Plan) : Str := p.2.1
private def cols (p : Plan) : Str := p.2.2.1
private def threshold (p : Plan) : Str := p.2.2.2.1
private def precision (p : Plan) : Str := p.2.2.2.2.1
private def width (p : Plan) : Str := p.2.2.2.2.2.1
private def noiseWidth (p : Plan) : Str := p.2.2.2.2.2.2

private def secretEnd (p : Plan) : ℕ := (width p).length*((rows p).length*(cols p).length+(rows p).length)

private def errorRead (p : Input × ℕ) : Str :=
  let b := (noiseWidth p.1.1).length
  (((p.1.2.drop (secretEnd p.1.1)).drop (p.2*b))).take b

@[local fun_prop] private theorem poly_noiseWidth : Poly noiseWidth := by unfold noiseWidth; fun_prop


@[local fun_prop] private theorem poly_q : Poly q := by unfold q; fun_prop
@[local fun_prop] private theorem poly_sigma : Poly sigma := by unfold sigma; fun_prop
@[local fun_prop] private theorem poly_rows : Poly rows := by unfold rows; fun_prop
@[local fun_prop] private theorem poly_cols : Poly cols := by unfold cols; fun_prop
@[local fun_prop] private theorem poly_threshold : Poly threshold := by unfold threshold; fun_prop
@[local fun_prop] private theorem poly_precision : Poly precision := by unfold precision; fun_prop
@[local fun_prop] private theorem poly_width : Poly width := by unfold width; fun_prop

private def slot (p : Input × ℕ) : Str :=
  (p.1.2.drop (p.2 * (width p.1.1).length)).take (width p.1.1).length

private theorem poly_slot : Poly slot := by
  let hW : Input × ℕ → ℕ := fun p => (width p.1.1).length
  have hw : Poly hW := by dsimp [hW]; fun_prop
  have hstart : Poly (fun p : Input × ℕ => p.2 * hW p) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair Poly.snd hw)
  have hdrop : Poly (fun p : Input × ℕ => p.1.2.drop (p.2 * hW p)) :=
    Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2) ⟨PolyProgram.listDrop encodeBool false⟩
      (Poly.pair (by fun_prop) hstart)
  exact Poly.comp (f := fun p : Str × ℕ => p.1.take p.2) ⟨PolyProgram.listTake encodeBool false⟩
    (Poly.pair hdrop hw)

private def uniformSlot (p : Input × ℕ) : ℕ := Word.value (slot p) % q p.1.1

private theorem poly_uniformSlot : Poly uniformSlot :=
  Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod
    (Poly.pair (Poly.comp (f := Word.value) poly_wordValue poly_slot) (by fun_prop))

private theorem poly_errorRead : Poly errorRead := by
  let offset (p : Input × ℕ) := secretEnd p.1.1
  let b (p : Input × ℕ) := (noiseWidth p.1.1).length
  have hS : Poly offset := by unfold offset secretEnd width rows cols; fun_prop
  have hW : Poly b := by unfold b; fun_prop
  have hstart : Poly (fun p : Input × ℕ => p.2 * b p) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1*p.2) Poly.nat_mul (Poly.pair Poly.snd hW)
  have hDrop : Poly (fun p : Input × ℕ => p.1.2.drop (offset p)) :=
    Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
      ⟨PolyProgram.listDrop encodeBool false⟩ (Poly.pair (by fun_prop) hS)
  have hD := Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
      ⟨PolyProgram.listDrop encodeBool false⟩ (Poly.pair hDrop hstart)
  exact Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    ⟨PolyProgram.listTake encodeBool false⟩ (Poly.pair hD hW)

private def gaussianSlot (p : Input × ℕ) : ℕ :=
  let plan := p.1.1
  let cutoff := (threshold plan).length
  let x := scalarGaussianOffset (sigma plan) cutoff (precision plan).length (Word.value (errorRead p))
  ((x + q plan * (cutoff + 1)) - cutoff) % q plan

private theorem poly_gaussianSlot : Poly gaussianSlot := by
  let cutoff : Input × ℕ → ℕ := fun p => (threshold p.1.1).length
  let modulus : Input × ℕ → ℕ := fun p => q p.1.1
  have hc : Poly cutoff := by unfold cutoff; fun_prop
  have hq : Poly modulus := by unfold modulus; fun_prop
  have hs : Poly (fun p : Input × ℕ => sigma p.1.1) := by fun_prop
  have hcl : Poly (fun p : Input × ℕ => threshold p.1.1) := by fun_prop
  have hp : Poly (fun p : Input × ℕ => precision p.1.1) := by fun_prop
  let y : Input × ℕ → ℕ := fun p =>
    scalarGaussianOffset (sigma p.1.1) (cutoff p) (precision p.1.1).length (Word.value (errorRead p))
  have hy : Poly y := Poly.comp (f := fun z : (ℕ × Clock × Clock) × Clock =>
      scalarGaussianOffset z.1.1 z.1.2.1.length z.1.2.2.length (Word.value z.2))
      scalarGaussianOffset_clock_poly (Poly.pair (Poly.pair hs (Poly.pair hcl hp)) poly_errorRead)
  have hval : Poly (fun p : Input × ℕ => y p + modulus p * (cutoff p + 1) - cutoff p) := by
    have hplus : Poly (fun p : Input × ℕ => cutoff p + 1) :=
      Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add
        (Poly.pair hc (Automatic.Poly.const (1 : ℕ)))
    have hmul := Poly.comp (f := fun z : ℕ × ℕ => z.1*z.2) Poly.nat_mul (Poly.pair hq hplus)
    have hadd := Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add (Poly.pair hy hmul)
    exact Poly.comp (f := fun z : ℕ × ℕ => z.1-z.2) Poly.nat_sub (Poly.pair hadd hc)
  exact Poly.comp (f := fun z : ℕ × ℕ => z.1%z.2) poly_mod (Poly.pair hval hq)

private def matrixRows (p : Input) : NativeMatrix :=
  cells (fun x => uniformSlot (x.1.1.1, x.1.2*(cols x.1.1.1.1).length+x.2))
    (p, rows p.1, cols p.1)

private theorem poly_matrixRows : Poly matrixRows := by
  let f (x : (Grid Input × ℕ) × ℕ) :=
    uniformSlot (x.1.1.1, x.1.2*(cols x.1.1.1.1).length+x.2)
  have hf : Poly f := by
    unfold f
    exact Poly.comp (f := uniformSlot)
      (g := fun x : (Grid Input × ℕ) × ℕ => (x.1.1.1, x.1.2*(cols x.1.1.1.1).length+x.2))
      poly_uniformSlot (by fun_prop)
  exact Poly.comp (f := cells f) (poly_cells hf) (by fun_prop)

private def secretRow (p : Input) : List ℕ :=
  (List.range (rows p.1).length).map fun j =>
    uniformSlot (p, (rows p.1).length * (cols p.1).length + j)

private theorem poly_secretRow : Poly secretRow := by
  have hi := Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices
    (show Poly (fun p : Input => rows p.1) by fun_prop)
  exact Poly.list_map (Poly.comp (f := uniformSlot)
    (g := fun p : Input × ℕ => (p.1, (rows p.1.1).length * (cols p.1.1).length + p.2))
    poly_uniformSlot (by fun_prop)) hi

private def errorRow (p : Input) : List ℕ :=
  (List.range (cols p.1).length).map fun j => gaussianSlot (p,j)

private theorem poly_errorRow : Poly errorRow := by
  have hi := Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices
    (show Poly (fun p : Input => cols p.1) by fun_prop)
  exact Poly.list_map poly_gaussianSlot hi

private def productRow (p : Input) : List ℕ :=
  (modularMatrixMul (q p.1, [secretRow p],
      PPSLattice.NativeNandMachine.columns (matrixRows p, cols p.1, rows p.1))).headD []

attribute [local fun_prop] poly_matrixRows poly_secretRow poly_errorRow
  PPSLattice.NativeNandMachine.poly_columns poly_modularMatrixMul

private theorem poly_productRow : Poly productRow := by
  have hp : Poly (fun p : Input => modularMatrixMul
      (q p.1, [secretRow p], PPSLattice.NativeNandMachine.columns (matrixRows p, cols p.1, rows p.1))) := by
    fun_prop
  rw [show productRow = fun p : Input => (modularMatrixMul
    (q p.1, [secretRow p], PPSLattice.NativeNandMachine.columns (matrixRows p, cols p.1, rows p.1))).head?.getD [] by
    funext p
    simp [productRow]]
  exact Poly.list_head_comp [] hp

private def syndrome (p : Input) : List ℕ :=
  ((productRow p).zip (errorRow p)).map fun ab => (ab.1+ab.2)%(q p.1)

private theorem poly_syndrome : Poly syndrome := by
  have hs : Poly (fun p : Input => (productRow p).zip (errorRow p)) :=
    Poly.comp (f := fun x : List ℕ × List ℕ => x.1.zip x.2) Poly.list_zip
      (Poly.pair poly_productRow poly_errorRow)
  exact Poly.list_map (Poly.comp (f := fun a : ℕ × ℕ × ℕ => (a.2.1+a.2.2)%a.1)
    (g := fun p : Input × ℕ × ℕ => (q p.1.1,p.2)) poly_mod_add (by fun_prop)) hs

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem uniformSlot_val (p : Input × ℕ) :
    uniformSlot p = (scalarResidue (q p.1.1) (readSlot (width p.1.1).length p.1.2 p.2)).val := by
  simp [uniformSlot, slot, scalarResidue, readSlot, ZMod.val_natCast]

private theorem gaussianSlot_val (p : Input × ℕ) [NeZero (q p.1.1)] :
    gaussianSlot p = (scalarErrorResidue (q p.1.1) (sigma p.1.1)
      (threshold p.1.1).length (precision p.1.1).length
      (readSlot (noiseWidth p.1.1).length (p.1.2.drop (secretEnd p.1.1)) p.2)).val := by
  let T := (threshold p.1.1).length
  let x := scalarGaussianOffset (sigma p.1.1) T (precision p.1.1).length (Word.value (errorRead p))
  let Q := q p.1.1
  have hQ : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have ht : T ≤ x+Q*(T+1) := by
    have h := Nat.mul_le_mul_right (T+1) hQ
    simp only [one_mul] at h
    omega
  calc
    gaussianSlot p = ((x+Q*(T+1)-T : ℕ) : ZMod Q).val := (ZMod.val_natCast Q _).symm
    _ = _ := by
      congr 1
      rw [Nat.cast_sub ht]
      simp [x, Q, T, errorRead, readSlot, scalarErrorResidue]

private noncomputable def ringMatrix (p : Input) :
    Matrix (Fin (rows p.1).length) (Fin (cols p.1).length) (ZMod (q p.1)) :=
  Matrix.of fun i j => scalarResidue (q p.1)
    (readSlot (width p.1).length p.2 (i.val*(cols p.1).length+j.val))

private noncomputable def ringSecret (p : Input) :
    Matrix (Fin 1) (Fin (rows p.1).length) (ZMod (q p.1)) :=
  Matrix.of fun _ i => scalarResidue (q p.1)
    (readSlot (width p.1).length p.2 ((rows p.1).length * (cols p.1).length+i.val))

private noncomputable def ringError (p : Input) :
    Fin (cols p.1).length → ZMod (q p.1) :=
  fun j => scalarErrorResidue (q p.1) (sigma p.1) (threshold p.1).length
    (precision p.1).length (readSlot (noiseWidth p.1).length (p.2.drop (secretEnd p.1)) j.val)

private theorem matrixRows_eq (p : Input) : matrixRows p = NativeNandMachine.matRows (ringMatrix p) := by
  simp only [matrixRows, cells, map_range_eq_ofFn, NativeNandMachine.matRows]
  congr 1
  funext i
  congr 1
  funext j
  exact uniformSlot_val (p, i.val*(cols p.1).length+j.val)

private theorem secretRow_eq (p : Input) :
    [secretRow p] = NativeNandMachine.matRows (ringSecret p) := by
  simp only [secretRow, map_range_eq_ofFn, NativeNandMachine.matRows, List.ofFn_succ, List.ofFn_zero]
  congr 2
  funext i
  exact uniformSlot_val (p, (rows p.1).length*(cols p.1).length+i.val)

private theorem productRow_eq (p : Input) [NeZero (q p.1)] :
    productRow p = List.ofFn fun j => ((ringSecret p * ringMatrix p) 0 j).val := by
  rw [productRow, secretRow_eq, matrixRows_eq,
    NativeNandMachine.mul_eq (ringSecret p) (ringMatrix p) (rows p.1) (cols p.1) rfl rfl]
  simp [NativeNandMachine.matRows, List.ofFn_succ]

private theorem errorRow_eq (p : Input) [NeZero (q p.1)] :
    errorRow p = List.ofFn fun j => (ringError p j).val := by
  simp only [errorRow, map_range_eq_ofFn, ringError]
  congr 1
  funext j
  apply gaussianSlot_val

private theorem syndrome_eq (p : Input) [NeZero (q p.1)] :
    syndrome p = List.ofFn fun j => (((ringSecret p * ringMatrix p) 0 j)+ringError p j).val := by
  rw [syndrome, productRow_eq, errorRow_eq]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < (cols p.1).length := by simpa using h₂
    simp [ZMod.val_add]

/-- The response vector computed by the two-slot-width finite sampler. -/
def responseValues (p : Input) : List ℕ := syndrome p

theorem responseValues_poly : Poly responseValues := poly_syndrome

theorem responseValues_eq (p : Input) [NeZero (q p.1)] :
    let out := lweFixedSlotSample (q p.1) (rows p.1).length (cols p.1).length (sigma p.1)
      (threshold p.1).length (precision p.1).length (width p.1).length (noiseWidth p.1).length p.2
    responseValues p = List.ofFn (fun j => (out.2 j).val) := by
  dsimp only
  unfold responseValues
  rw [syndrome_eq]
  congr 1
  funext j
  have hOld := congrArg Prod.snd
    (lweFixedSlotSample_eq_indexed (q p.1) (rows p.1).length (cols p.1).length
      (sigma p.1) (threshold p.1).length (precision p.1).length (width p.1).length p.2)
  have hLin := congrFun hOld j
  unfold lweFixedSlotSample indexedLWESample at hLin
  dsimp only at hLin
  rw [sampleFairChunks_apply, List.drop_drop] at hLin
  have hOff : (width p.1).length * (cols p.1).length * (rows p.1).length +
      (width p.1).length * (rows p.1).length = secretEnd p.1 := by unfold secretEnd; ring
  have hRead : readSlot (width p.1).length p.2
      ((rows p.1).length*(cols p.1).length+(rows p.1).length+j.val) =
      readSlot (width p.1).length (p.2.drop (secretEnd p.1)) j.val := by
    unfold readSlot secretEnd
    rw [List.drop_drop]
    congr 2
    ring
  rw [hOff,hRead] at hLin
  have hCore := add_right_cancel hLin
  congr 1
  unfold lweFixedSlotSample ringError ringSecret ringMatrix
  dsimp only
  rw [sampleFairChunks_apply,List.drop_drop,hOff,Matrix.mul_apply]
  rw [hCore]
  rfl

theorem responseValues_clock_eq (Q S : ℕ) [NeZero Q] (ns ms ts rs bs es tape : Str) :
    let out := lweFixedSlotSample Q ns.length ms.length S ts.length rs.length bs.length es.length tape
    responseValues (((Q,S),ns,ms,ts,rs,bs,es),tape) = List.ofFn (fun j => (out.2 j).val) := by
  let p : Input := (((Q,S),ns,ms,ts,rs,bs,es),tape)
  letI : NeZero (q p.1) := ‹NeZero Q›
  exact responseValues_eq p

end LWEPRG.NativeSampler
end PPSLattice

end

section

set_option autoImplicit false
set_option maxHeartbeats 2600000
open Filter

namespace PPSLattice.LWEPRG

def precision (n : ℕ) : ℕ := (n+2).size ^ 2

def noiseCut (n σ : ℕ) : ℕ := 2*σ^2 + precision n+1

def sampleCount (n : ℕ) : ℕ := (n+2)^2

def uniformWidth (n q : ℕ) : ℕ := q.size+precision n

def errorWidth (n σ : ℕ) : ℕ := 2*precision n+(2*noiseCut n σ+1).size

def outputWidth (n q : ℕ) : ℕ := q.size-precision n-1

/-- Precision is superlogarithmic, so even after multiplying by polynomially
many samples the dyadic approximation errors are asymptotically negligible. -/
theorem precision_error_negligible : NoisyOWMPC.Negligible
    (fun n => ((2:ℝ)⁻¹)^precision n) := by
  refine ⟨fun n => by positivity,?_⟩
  intro c hc
  let k := ⌈c⌉₊
  refine ⟨2^k,?_⟩
  intro n hn
  change 2^k ≤ n at hn
  have hk : k ≤ (n+2).size := (Nat.lt_size.mpr (hn.trans (Nat.le_add_right _ _))).le
  have h1 : 1 ≤ n := (Nat.one_le_pow _ _ (by decide)).trans hn
  have hR : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hpos : (0:ℝ) < n := by linarith
  have hcap : (n:ℝ) ≤ (2:ℝ)^(n+2).size := by
    exact_mod_cast (Nat.le_add_right n 2).trans (Nat.lt_size_self (n+2)).le
  calc
    ((2:ℝ)⁻¹)^precision n = 1/(((2:ℝ)^(n+2).size)^(n+2).size) := by
      simp [precision,pow_two,pow_mul,inv_pow,one_div]
    _ ≤ 1/(n:ℝ)^(n+2).size :=
      one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hcap _)
    _ = (n:ℝ)^(-((n+2).size:ℝ)) := by rw [Real.rpow_neg hpos.le,Real.rpow_natCast,one_div]
    _ ≤ (n:ℝ)^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg ((Nat.le_ceil c).trans (by exact_mod_cast hk)))

private theorem size_le_log (n : ℕ) (h : 0 < n) :
    (n.size:ℝ) ≤ Real.log (n:ℝ)/Real.log 2+1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNat := Nat.lt_size.mp (show n.size-1 < n.size by
    have hh := Nat.size_pos.mpr h
    omega)
  have hCast : (2:ℝ)^(n.size-1) ≤ n := by exact_mod_cast hNat
  have hR := Real.log_le_log (by positivity) hCast
  rw [Real.log_pow] at hR
  have hSub : ((n.size-1:ℕ):ℝ) = (n.size:ℝ)-1 := by
    rw [Nat.cast_sub (Nat.size_pos.mpr h), Nat.cast_one]
  rw [hSub] at hR
  have hRatio := (le_div_iff₀ hlog).mpr hR
  linarith

private theorem size_eventually_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n+2).size:ℝ) ≤ (n:ℝ)^δ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSmall := (isLittleO_log_rpow_atTop hδ).bound (show 0 < Real.log 2 / 4 by positivity)
  have hNat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hSmall
  have hGrowth := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hNat,hGrowth,eventually_ge_atTop (3:ℕ)] with n hs hg hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  change ‖Real.log (n:ℝ)‖ ≤ (Real.log 2/4)*‖(n:ℝ)^δ‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn1),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hs
  change (2:ℝ) ≤ (n:ℝ)^δ at hg
  have ht := size_le_log (n+2) (by omega)
  have hlog2 := Real.log_le_log (show 0 < (n:ℝ)+2 by positivity)
    (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlog2
  have hcast : ((n+2:ℕ):ℝ) = (n:ℝ)+2 := by norm_cast
  rw [hcast] at ht
  have hu : Real.log ((n:ℝ)+2)/Real.log 2 ≤ (n:ℝ)^δ/2 := by
    apply (div_le_iff₀ hlog).mpr
    norm_num at hlog2
    nlinarith only [hlog2,hs]
  linarith

private theorem noiseCut_size_bound (σ : ℕ → ℕ) (hσ : ∃ c, ∀ n, σ n ≤ (n+2)^c) :
    ∃ C, ∀ n, (2*noiseCut n (σ n)+1).size ≤ C*(n+2).size := by
  obtain ⟨d,hd⟩ := hσ
  let C := 2*d+8
  refine ⟨C,fun n => ?_⟩
  have hn : n+2 < 2^(n+2).size := Nat.lt_size_self _
  have hs : 0 < C := by unfold C; omega
  have hbase : 2 ≤ n+2 := by omega
  have hσ' : σ n ^ 2 ≤ (n+2)^(2*d) := by
    rw [Nat.mul_comm 2 d,pow_mul]
    exact Nat.pow_le_pow_left (hd n) 2
  have hp : precision n ≤ (n+2)^2 :=
    Nat.pow_le_pow_left ((Nat.size_le.mpr ((Nat.lt_two_pow_self : n+2 < 2^(n+2))))) _
  let p := max (2*d) 2
  have hσp : σ n ^ 2 ≤ (n+2)^p := hσ'.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hpp : precision n ≤ (n+2)^p := hp.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have h9 : 9 ≤ (n+2)^4 := (show 9 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_left hbase 4)
  have h1 : 1 ≤ (n+2)^p := Nat.one_le_pow _ _ (by omega)
  have hsum : 2*noiseCut n (σ n)+1 ≤ (n+2)^C := by
    have hh : 2*noiseCut n (σ n)+1 ≤ 9*(n+2)^p := by unfold noiseCut; omega
    apply hh.trans
    calc
      _ ≤ (n+2)^4 * (n+2)^p := Nat.mul_le_mul_right _ h9
      _ = (n+2)^(4+p) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold p C; omega)
  apply Nat.size_le.mpr
  rw [Nat.mul_comm C (n+2).size,pow_mul]
  exact hsum.trans_lt (Nat.pow_lt_pow_left hn hs.ne')

private theorem modulus_bits_large {ε : ℝ} {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) (n : ℕ) : (n:ℝ)^ε < ((q n).size:ℝ) := by
  have hχ : (1:ℝ) ≤ χ n := by exact_mod_cast h.2.1 n
  have hRatio : (2:ℝ)^((n:ℝ)^ε) ≤ (q n : ℝ) / (χ n : ℝ) := h.2.2.2.1 n
  have hq : (q n : ℝ) / (χ n : ℝ) ≤ q n :=
    div_le_self (by positivity) hχ
  have hPow : ((q n : ℕ):ℝ) < (2:ℝ)^((q n).size:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_size_self (q n)
  by_contra h'
  exact (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_not_gt h')))
    ((hRatio.trans hq).trans_lt hPow)

/-- The modulus leaves enough unused width for the secret and finite Gaussian
tickets. The bound accounts for the original raw matrix blocks on both sides. -/
theorem eventually_width_margin {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) :
    ∀ᶠ n : ℕ in atTop, 16*(precision n+(2*noiseCut n (χ n)+1).size+2) ≤ (q n).size := by
  obtain ⟨C,hC⟩ := noiseCut_size_bound χ h.2.2.1
  have hδ : 0 < ε/4 := by positivity
  have h2δ : 0 < ε/2 := by positivity
  have hBig := ((tendsto_rpow_atTop h2δ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop ((16:ℝ)*(C+3)))
  filter_upwards [size_eventually_le_rpow hδ,hBig,eventually_ge_atTop (1:ℕ)] with n hs hB hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  let z : ℝ := (n:ℝ)^(ε/4)
  have hz : 1 ≤ z := Real.one_le_rpow hnR hδ.le
  have hz2 : (n:ℝ)^(ε/2) = z^2 := by
    unfold z
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  change (16:ℝ)*(C+3) ≤ (n:ℝ)^(ε/2) at hB
  rw [hz2] at hB
  have hnε : (n:ℝ)^ε = z^2*z^2 := by
    rw [← hz2,← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hPrec : ((precision n : ℕ):ℝ) ≤ z^2 := by
    unfold precision
    push_cast
    exact pow_le_pow_left₀ (by positivity) hs _
  have hCut : (((2*noiseCut n (χ n)+1).size:ℕ):ℝ) ≤ (C:ℝ)*z := by
    have ht : (((2*noiseCut n (χ n)+1).size:ℕ):ℝ) ≤ C*((n+2).size:ℝ) := by exact_mod_cast hC n
    exact ht.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hq := modulus_bits_large h n
  rw [hnε] at hq
  have hzsq : 1 ≤ z^2 := one_le_pow₀ hz
  have hCut' : (((2*noiseCut n (χ n)+1).size:ℕ):ℝ) ≤ (C:ℝ)*z^2 :=
    hCut.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hcalc : (16:ℝ)*((precision n:ℝ)+((2*noiseCut n (χ n)+1).size:ℝ)+2) ≤ (q n).size := by
    calc
      _ ≤ (16:ℝ)*(C+3)*z^2 := by nlinarith only [hPrec,hCut',hzsq]
      _ ≤ z^2*z^2 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ _ := hq.le
  exact_mod_cast hcalc

theorem sampleCount_output_surplus (n q σ : ℕ)
    (h : 16*(precision n+(2*noiseCut n σ+1).size+2) ≤ q.size) :
    uniformWidth n q * n + errorWidth n σ * sampleCount n + 1 ≤
      outputWidth n q * sampleCount n := by
  let b := uniformWidth n q
  let e := errorWidth n σ
  let w := outputWidth n q
  let m := sampleCount n
  have hb : b ≤ 2*q.size := by unfold b uniformWidth; omega
  have hwe : e ≤ w := by unfold e w errorWidth outputWidth; omega
  have hw : q.size ≤ 2*(w-e) := by unfold e w errorWidth outputWidth; omega
  have hm : 4*n+2 ≤ m := by unfold m sampleCount; nlinarith
  have hq : 1 ≤ q.size := by omega
  have hBudget : 2*(b*n+1) ≤ 2*((w-e)*m) := calc
    _ ≤ (4*n+2)*q.size := by
      have hu := Nat.mul_le_mul_right n hb
      simp only [Nat.add_mul,Nat.mul_assoc] at hu ⊢
      rw [Nat.mul_comm q.size n] at hu
      omega
    _ ≤ m*q.size := Nat.mul_le_mul_right _ hm
    _ ≤ m*(2*(w-e)) := Nat.mul_le_mul_left _ hw
    _ = 2*((w-e)*m) := by ac_rfl
  have hRest : b*n+1 ≤ (w-e)*m := by omega
  have hx : (w-e)*m + e*m = w*m := by rw [← Nat.add_mul,Nat.sub_add_cancel hwe]
  change b*n+e*m+1 ≤ w*m
  omega

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.LWEPRG

theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  exact ⟨h.program.congr _ (by
    intro xs
    simp [encNat, List.map_const'])⟩

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

theorem nat_size_poly : Poly Nat.size := by
  have h := Poly.comp (f := List.length) Poly.list_length poly_binaryDigits
  exact ⟨h.program.congr _ (by intro n; simp [Function.comp_def,Nat.size_eq_bits_len])⟩

/-- Produce a unary clock of the desired length, capped by the input tape. -/
def capClock (w : Str) (k : ℕ) : Str := (w.take k).map (fun _ => false)

theorem capClock_poly : Poly (fun x : Str × ℕ => capClock x.1 x.2) :=
  Poly.list_map (Automatic.Poly.const false) (takeBits_poly Poly.fst Poly.snd)

theorem capClock_eq (w : Str) (k : ℕ) (hk : k ≤ w.length) :
    capClock w k = List.replicate k false := by simp [capClock, List.map_const', Nat.min_eq_left hk]


def seedWidth (n q σ : ℕ) : ℕ :=
  let b := uniformWidth n q
  let m := sampleCount n
  b*m*n + b*n + errorWidth n σ*m

def rawWidth (n q : ℕ) : ℕ := uniformWidth n q * sampleCount n * n

def fullWidth (n q : ℕ) : ℕ := rawWidth n q + outputWidth n q*sampleCount n

noncomputable def fullCandidate (q σ n : ℕ) (w : Str) : Str :=
  let m := sampleCount n
  let b := uniformWidth n q
  let out := lweFixedSlotSample q n m σ (noiseCut n σ) (precision n) b (errorWidth n σ) w
  w.take (rawWidth n q) ++ (List.ofFn fun j => AvoidPlast.fixedBits (outputWidth n q) (out.2 j).val).flatten

noncomputable def output (q σ n : ℕ) (w : Str) : Str :=
  let t := seedWidth n q σ
  if t+1 ≤ fullWidth n q then (fullCandidate q σ n w).take (t+1)
  else w.take t ++ [false]

private theorem fieldBits_length {m : ℕ} (k : ℕ) (v : Fin m → ℕ) :
    (List.ofFn fun j => AvoidPlast.fixedBits k (v j)).flatten.length = k*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append]
    have ht : (List.ofFn fun j : Fin m => AvoidPlast.fixedBits k (v j.succ)).flatten.length = k*m :=
      ih (Fin.tail v)
    rw [ht]
    simp [AvoidPlast.fixedBits,Nat.mul_succ,Nat.add_comm]

theorem fullCandidate_length (q σ n : ℕ) (w : Str) (h : rawWidth n q ≤ w.length) :
    (fullCandidate q σ n w).length = fullWidth n q := by
  unfold fullCandidate fullWidth
  dsimp only
  rw [List.length_append,List.length_take,Nat.min_eq_left h,fieldBits_length]

theorem output_length (q σ n : ℕ) (w : Str) (h : w.length = seedWidth n q σ) :
    (output q σ n w).length = seedWidth n q σ+1 := by
  unfold output
  dsimp only
  have hr : rawWidth n q ≤ w.length := by
    rw [h]
    unfold rawWidth seedWidth
    dsimp only
    omega
  split
  · rw [List.length_take,fullCandidate_length q σ n w hr,Nat.min_eq_left (by assumption)]
  · simp [h]

/-- Fixed-width binary representation using a unary clock to limit the output. -/
def clockBits (p : Str × ℕ) : Str := AvoidPlast.fixedBits p.1.length p.2

theorem poly_clockBits : Poly clockBits := by
  unfold clockBits AvoidPlast.fixedBits
  have hL : Poly (fun p : Str × ℕ => List.range p.1.length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices Poly.fst
  have hB : Poly (fun p : (Str × ℕ) × ℕ => p.1.2.testBit p.2) :=
    Poly.comp (f := fun t : ℕ × ℕ => t.1.testBit t.2) poly_testBit (show Poly (fun p : (Str × ℕ) × ℕ => (p.1.2,p.2)) by fun_prop)
  exact Poly.list_map hB hL

attribute [local fun_prop] nat_size_poly

theorem poly_precision : Poly precision := by
  unfold precision
  simp only [pow_two]
  fun_prop

private theorem poly_noiseCut : Poly (fun p : ℕ × ℕ => noiseCut p.1 p.2) := by
  unfold noiseCut
  simp only [pow_two]
  have h : Poly (fun p : ℕ × ℕ => precision p.1) := Poly.comp poly_precision Poly.fst
  fun_prop

theorem poly_sampleCount : Poly sampleCount := by unfold sampleCount; simp [pow_two]; fun_prop

theorem poly_uniformWidth : Poly (fun p : ℕ × ℕ => uniformWidth p.1 p.2) := by
  unfold uniformWidth
  have h : Poly (fun p : ℕ × ℕ => precision p.1) := Poly.comp poly_precision Poly.fst
  fun_prop

theorem poly_errorWidth : Poly (fun p : ℕ × ℕ => errorWidth p.1 p.2) := by
  unfold errorWidth
  have h : Poly (fun p : ℕ × ℕ => precision p.1) := Poly.comp poly_precision Poly.fst
  have hj : Poly (fun p : ℕ × ℕ => noiseCut p.1 p.2) := poly_noiseCut
  fun_prop

theorem poly_outputWidth : Poly (fun p : ℕ × ℕ => outputWidth p.1 p.2) := by
  unfold outputWidth
  have h : Poly (fun p : ℕ × ℕ => precision p.1) := Poly.comp poly_precision Poly.fst
  fun_prop

abbrev Request := (ℕ × ℕ × ℕ) × Str × Str

/-- Inputs are n, q, sigma and the independent seed, plus a public unary budget
for the requested table and sample dimensions. -/
def runCandidate (x : Request) : Str :=
  let n := x.1.1
  let q := x.1.2.1
  let σ := x.1.2.2
  let budget := x.2.1
  let seed := x.2.2
  let m := sampleCount n
  let b := uniformWidth n q
  let e := errorWidth n σ
  let k := outputWidth n q
  let t := b*m*n+b*n+e*m
  let C j := capClock budget j
  if t+1 ≤ b*m*n+k*m then
    let plan : NativeSampler.Plan :=
      ((q,σ),C n,C m,C (noiseCut n σ),C (precision n),C b,C e)
    let responses := NativeSampler.responseValues (plan,seed)
    let bits := responses.flatMap fun v => clockBits (C k,v)
    (seed.take (b*m*n) ++ bits).take (t+1)
  else seed.take t ++ [false]

theorem runCandidate_poly : Poly runCandidate := by
  unfold runCandidate
  dsimp only
  let n (x : Request) := x.1.1
  let q (x : Request) := x.1.2.1
  let σ (x : Request) := x.1.2.2
  let budget (x : Request) := x.2.1
  let seed (x : Request) := x.2.2
  let m (x : Request) := sampleCount (n x)
  let b (x : Request) := uniformWidth (n x) (q x)
  let e (x : Request) := errorWidth (n x) (σ x)
  let k (x : Request) := outputWidth (n x) (q x)
  let raw (x : Request) := b x*m x*n x
  let t (x : Request) := raw x+b x*n x+e x*m x
  have hn : Poly n := by unfold n; fun_prop
  have hq : Poly q := by unfold q; fun_prop
  have hσ : Poly σ := by unfold σ; fun_prop
  have hBudget : Poly budget := by unfold budget; fun_prop
  have hSeed : Poly seed := by unfold seed; fun_prop
  have hm : Poly m := Poly.comp poly_sampleCount hn
  have hb : Poly b := Poly.comp poly_uniformWidth (Poly.pair hn hq)
  have he : Poly e := Poly.comp poly_errorWidth (Poly.pair hn hσ)
  have hk : Poly k := Poly.comp poly_outputWidth (Poly.pair hn hq)
  have hT := Poly.comp poly_noiseCut (Poly.pair hn hσ)
  have hR := Poly.comp poly_precision hn
  have hC {j : Request → ℕ} (hj : Poly j) : Poly (fun x : Request => capClock (budget x) (j x)) :=
    Poly.comp (f := fun p : Str × ℕ => capClock p.1 p.2) capClock_poly (Poly.pair hBudget hj)
  have hPlan := Poly.pair (Poly.pair hq hσ)
    (Poly.pair (hC hn) (Poly.pair (hC hm) (Poly.pair (hC hT) (Poly.pair (hC hR) (Poly.pair (hC hb) (hC he))))))
  have hResp := Poly.comp NativeSampler.responseValues_poly (Poly.pair hPlan hSeed)
  have hCapK : Poly (fun x : Request × ℕ => capClock (budget x.1) (k x.1)) :=
    Poly.comp (f := fun x : Request => capClock (budget x) (k x)) (hC hk) Poly.fst
  have hBits := Poly.list_flatMap (f := fun (x : Request) v => clockBits (capClock (budget x) (k x),v))
    (Poly.comp (f := clockBits) poly_clockBits (Poly.pair hCapK Poly.snd)) hResp
  have hraw : Poly raw := by unfold raw; fun_prop
  have ht : Poly t := by unfold t; fun_prop
  have htPlus : Poly (fun x : Request => t x+1) := by fun_prop
  have hTake := takeBits_poly (Poly.comp Poly.list_append (Poly.pair (takeBits_poly hSeed hraw) hBits)) htPlus
  have hElse : Poly (fun x : Request => (seed x).take (t x) ++ [false]) :=
    Poly.comp Poly.list_append (Poly.pair (takeBits_poly hSeed ht)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const [false]))
  have hFull : Poly (fun x : Request => raw x+k x*m x) := by fun_prop
  exact Poly.ite_prop (p := fun x : Request => t x+1 ≤ raw x+k x*m x)
    (Poly.comp Poly.nat_le (Poly.pair htPlus hFull)) hTake hElse

theorem runCandidate_eq (n q σ : ℕ) [NeZero q] (budget seed : Str)
    (hn : n ≤ budget.length) (hm : sampleCount n ≤ budget.length) (ht : noiseCut n σ ≤ budget.length)
    (hr : precision n ≤ budget.length) (hb : uniformWidth n q ≤ budget.length)
    (he : errorWidth n σ ≤ budget.length) (hk : outputWidth n q ≤ budget.length) :
    runCandidate ((n,q,σ),budget,seed) = output q σ n seed := by
  unfold runCandidate output seedWidth fullWidth rawWidth fullCandidate
  dsimp only
  rw [capClock_eq _ _ hn,capClock_eq _ _ hm,capClock_eq _ _ ht,capClock_eq _ _ hr,
    capClock_eq _ _ hb,capClock_eq _ _ he,capClock_eq _ _ hk]
  have hResp :
      NativeSampler.responseValues
        (((q,σ),List.replicate n false,List.replicate (sampleCount n) false,
          List.replicate (noiseCut n σ) false,List.replicate (precision n) false,
          List.replicate (uniformWidth n q) false,List.replicate (errorWidth n σ) false),seed) =
      List.ofFn (fun j =>
        ((lweFixedSlotSample q n (sampleCount n) σ (noiseCut n σ) (precision n)
          (uniformWidth n q) (errorWidth n σ) seed).2 j).val) := by
    let rs : Str := List.replicate n false
    let cs : Str := List.replicate (sampleCount n) false
    let ts : Str := List.replicate (noiseCut n σ) false
    let ps : Str := List.replicate (precision n) false
    let bs : Str := List.replicate (uniformWidth n q) false
    let es : Str := List.replicate (errorWidth n σ) false
    let value (a b t p k e : ℕ) :=
      List.ofFn (fun j : Fin b => ((lweFixedSlotSample q a b σ t p k e seed).2 j).val)
    calc
      _ = value rs.length cs.length ts.length ps.length bs.length es.length :=
        NativeSampler.responseValues_clock_eq q σ rs cs ts ps bs es seed
      _ = value n (sampleCount n) (noiseCut n σ) (precision n) (uniformWidth n q) (errorWidth n σ) := by
        simp only [rs,cs,ts,ps,bs,es,List.length_replicate]
      _ = _ := rfl

  rw [hResp]
  simp only [List.length_replicate,clockBits]
  split <;> rename_i h
  · simp [List.flatMap,List.map_ofFn,Function.comp_def,rawWidth]
  · rfl

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4400000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.LWEPRG

open HILL.PRG

private def clockPower : ℕ → Str → Str
  | 0, _ => [false]
  | d+1,w => w.flatMap fun _ => clockPower d w

private theorem clockPower_length (d : ℕ) (w : Str) : (clockPower d w).length = w.length^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hl (w' : Str) : (w'.flatMap fun _ => clockPower d w).length = w'.length*w.length^d := by
      induction w' with
      | nil => simp
      | cons b ws h => simp [List.flatMap_cons,Nat.add_mul,Nat.add_comm,h,ih]
    rw [clockPower,hl,pow_succ']

private theorem clockPower_poly (d : ℕ) : Poly (clockPower d) := by
  induction d with
  | zero => exact OAI.MetricKMedian.Binary.Automatic.Poly.const [false]
  | succ d ih =>
    exact Poly.list_flatMap (f := fun (x : Str) (_ : Bool) => clockPower d x)
      (Poly.comp ih Poly.fst) Poly.identity

def publicClock (d : ℕ) (w : Str) : Str := clockPower d (false::false::w)

@[simp] theorem publicClock_length (d : ℕ) (w : Str) :
    (publicClock d w).length = (w.length+2)^d := by simp [publicClock,clockPower_length,Nat.add_assoc]

theorem publicClock_poly (d : ℕ) : Poly (publicClock d) :=
  Poly.comp (f := clockPower d) (g := fun w : Str => false::false::w) (clockPower_poly d) (by fun_prop)

theorem raw_poly {f : Str → Str} (hf : Poly f) : QAlgorithms.Complexity.PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

private abbrev PB (f : ℕ → ℕ) := ∃ d : ℕ, ∀ n, f n ≤ (n+2)^d

private theorem pb_mono {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PB g) : PB f := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,fun n => (h n).trans (hd n)⟩

private theorem pb_add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let c := max a b
  refine ⟨c+1,fun n => ?_⟩
  have h₁ := (ha n).trans (Nat.pow_le_pow_right (show 1 ≤ n+2 by omega) (le_max_left a b))
  have h₂ := (hb n).trans (Nat.pow_le_pow_right (show 1 ≤ n+2 by omega) (le_max_right a b))
  rw [pow_succ']
  have h₃ := Nat.mul_le_mul_right ((n+2)^c) (show 2 ≤ n+2 by omega)
  dsimp only [c] at h₃ ⊢
  omega

private theorem pb_mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun n => (Nat.mul_le_mul (ha n) (hb n)).trans_eq (pow_add _ _ _).symm⟩

private theorem pb_c (k : ℕ) : PB (fun _ => k) :=
  ⟨k,fun n => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k)⟩

private theorem q_size_bounded {ε : ℝ} {q χ : ℕ → ℕ} (h : LWERegime ε q χ) :
    PB (fun n => (q n).size) := by
  obtain ⟨d,hd⟩ := PPSLattice.PolyTimeOn.outputLength_le_pow_of_inputLength_le_pow h.2.2.2.2.1
    (fun n => n+2) 1 (fun _ => by omega) (fun n => by simp [encNat])
  exact ⟨d,fun n => by simpa [encBin,Nat.size_eq_bits_len] using hd n⟩

def commonBudget (n q σ : ℕ) : ℕ :=
  n+sampleCount n+noiseCut n σ+precision n+uniformWidth n q+errorWidth n σ+
    outputWidth n q+(seedWidth n q σ+1)

theorem exists_public_bound {ε : ℝ} {q χ : ℕ → ℕ} (h : LWERegime ε q χ) :
    ∃ d : ℕ, ∀ n, commonBudget n (q n) (χ n) ≤ (n+2)^d := by
  have hN : PB id := ⟨1,by simp⟩
  have hM : PB sampleCount := ⟨2,fun _ => le_rfl⟩
  have hχ : PB χ := h.2.2.1
  have hQ := q_size_bounded h
  have hR : PB precision := ⟨2,fun n => Nat.pow_le_pow_left
    (Nat.size_le.mpr (Nat.lt_two_pow_self : n+2 < 2^(n+2))) 2⟩
  have hT : PB (fun n => noiseCut n (χ n)) := by
    simp only [noiseCut,pow_two]
    exact pb_add (pb_add (pb_mul (pb_c 2) (pb_mul hχ hχ)) hR) (pb_c 1)
  have hB : PB (fun n => uniformWidth n (q n)) := pb_add hQ hR
  have hE : PB (fun n => errorWidth n (χ n)) := by
    apply pb_mono (g:=fun n => 2*precision n+(2*noiseCut n (χ n)+1))
    · intro n
      unfold errorWidth
      have hs : (2*noiseCut n (χ n)+1).size ≤ 2*noiseCut n (χ n)+1 :=
        Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    · exact pb_add (pb_mul (pb_c 2) hR) (pb_add (pb_mul (pb_c 2) hT) (pb_c 1))
  have hK : PB (fun n => outputWidth n (q n)) := pb_mono
    (fun n => by unfold outputWidth; omega) hQ
  have hSeed : PB (fun n => seedWidth n (q n) (χ n)) :=
    pb_add (pb_add (pb_mul (pb_mul hB hM) hN) (pb_mul hB hN)) (pb_mul hE hM)
  have hAll := pb_add (pb_add (pb_add (pb_add (pb_add (pb_add hN hM) hT) hR) hB) hE)
    (pb_add hK (pb_add hSeed (pb_c 1)))
  apply pb_mono _ hAll
  intro n
  unfold commonBudget
  dsimp only [id]
  omega

/-- One single padded unary clock suffices for all finite generator parameters. -/
def uniParams (Q S : Str → Str) (w : Str) : ℕ × ℕ × ℕ :=
  let input := encNat w.length
  (w.length,Word.value (Q input),Word.value (S input))

theorem uniParams_poly (Q S : Str → Str) (hQ : Poly Q) (hS : Poly S) : Poly (uniParams Q S) := by
  exact Poly.pair Poly.list_length (Poly.pair
    (Poly.comp poly_wordValue (Poly.comp hQ encNatLength_poly))
    (Poly.comp poly_wordValue (Poly.comp hS encNatLength_poly)))

theorem uniParams_exact (Q S : Str → Str) (q χ : ℕ → ℕ)
    (hq : ∀ n, Q (encNat n) = encBin (q n)) (hσ : ∀ n, S (encNat n) = encBin (χ n))
    (w : Str) : uniParams Q S w = (w.length,q w.length,χ w.length) := by
  simp [uniParams,hq,hσ,encBin,Word.value_bits]

def headerCount (w : Str) := w.findIdx (! ·)

theorem headerCount_poly : Poly headerCount :=
  Poly.list_findIdx (f := fun (_ : Str) b => !b) (Poly.comp Poly.bool_not Poly.snd) Poly.identity

private theorem headerCount_eq (n : ℕ) (rest : Str) :
    headerCount (HILL.PRG.encAdvice n 0 rest) = n := by
  have he (p : Str) : (List.replicate n true ++ false :: p).findIdx (! ·) = n := by
    induction n with
    | zero => exact by simp [List.findIdx_cons]
    | succ n ih =>
      simp [List.replicate_succ,List.findIdx_cons,ih]
  exact he (false::rest)

theorem poly_seedWidth : Poly (fun p : ℕ × ℕ × ℕ => seedWidth p.1 p.2.1 p.2.2) := by
  unfold seedWidth
  dsimp only
  have hB : Poly (fun p : ℕ × ℕ × ℕ => uniformWidth p.1 p.2.1) :=
    Poly.comp poly_uniformWidth (show Poly (fun p : ℕ × ℕ × ℕ => (p.1,p.2.1)) by fun_prop)
  have hE : Poly (fun p : ℕ × ℕ × ℕ => errorWidth p.1 p.2.2) :=
    Poly.comp poly_errorWidth (show Poly (fun p : ℕ × ℕ × ℕ => (p.1,p.2.2)) by fun_prop)
  have hM : Poly (fun p : ℕ × ℕ × ℕ => sampleCount p.1) := Poly.comp poly_sampleCount Poly.fst
  fun_prop

private def runUnaryClock (d : ℕ) (Q S : Str → Str) (w : Str) : Str :=
  let (n,q,σ) := uniParams Q S w
  (capClock (publicClock d w) (seedWidth n q σ)).map fun _ => true

private theorem runUnaryClock_poly (d : ℕ) (Q S : Str → Str) (hQ : Poly Q) (hS : Poly S) :
    Poly (runUnaryClock d Q S) := by
  unfold runUnaryClock
  have hc := Poly.comp (f := fun p : Str × ℕ => capClock p.1 p.2) capClock_poly
    (Poly.pair (publicClock_poly d) (Poly.comp poly_seedWidth (uniParams_poly Q S hQ hS)))
  exact Poly.list_map (OAI.MetricKMedian.Binary.Automatic.Poly.const true) hc

private def runEnsemble (d : ℕ) (Q S : Str → Str) (w : Str) : Str :=
  let n := headerCount w
  let inp := w.take n
  runCandidate (uniParams Q S inp,publicClock d inp,w.drop (n+2))

private theorem runEnsemble_poly (d : ℕ) (Q S : Str → Str) (hQ : Poly Q) (hS : Poly S) :
    Poly (runEnsemble d Q S) := by
  have hP := takeBits_poly (Poly.identity : Poly (id : Str → Str)) headerCount_poly
  have hN : Poly (fun w : Str => headerCount w+2) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add (Poly.pair headerCount_poly (OAI.MetricKMedian.Binary.Automatic.Poly.const 2))
  exact Poly.comp (f := runCandidate) runCandidate_poly (Poly.pair (Poly.comp (uniParams_poly Q S hQ hS) hP)
    (Poly.pair (Poly.comp (publicClock_poly d) hP)
      (dropBits_poly (Poly.identity : Poly (id : Str → Str)) hN)))

private theorem ptimeParam_of_cap (t : ℕ → ℕ) (d : ℕ) (hT : ∀ n, t n ≤ (n+2)^d)
    (hPos : ∀ n, 1 ≤ n → 1 ≤ t n) (hM : Poly (fun w : Str => List.replicate (t w.length) true)) :
    PTimeParam t := by
  refine ⟨?_,raw_poly hM⟩
  let C := 3^d+d+1
  have hC : 0 < C := Nat.succ_pos _
  refine ⟨C,hC,?_⟩
  intro n hn
  have hnC : 1 ≤ C*n^C := Nat.mul_pos hC (Nat.pow_pos hn)
  have hB : t n ≤ C*n^C := calc
    _ ≤ (n+2)^d := hT n
    _ ≤ (3*n)^d := Nat.pow_le_pow_left (by omega) _
    _ = 3^d*n^d := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul ((Nat.le_add_right (3^d) d).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right hn ((Nat.le_add_left d (3^d)).trans (Nat.le_succ _)))
  have hReal : (1:ℝ) ≤ ((C*n^C:ℕ):ℝ) := by exact_mod_cast hnC
  have htReal : (1:ℝ) ≤ (t n:ℝ) := by exact_mod_cast hPos n hn
  have hu : (t n:ℝ) ≤ ((C*n^C:ℕ):ℝ) := by exact_mod_cast hB
  have hl : 1/((C*n^C:ℕ):ℝ) ≤ (t n:ℝ) := ((div_le_one (by linarith)).mpr hReal).trans htReal
  simpa only [Nat.cast_mul,Nat.cast_pow,Real.rpow_natCast] using And.intro hl hu

noncomputable def ensemble (q χ : ℕ → ℕ) : FunEns where
  t n := seedWidth n (q n) (χ n)
  ℓ n := seedWidth n (q n) (χ n)+1
  f _ n w := output (q n) (χ n) n w

/-- A concrete one-bit-stretch ensemble with an exact uniform evaluator. -/
theorem ensemble_ptime {ε : ℝ} {q χ : ℕ → ℕ} (h : LWERegime ε q χ) :
    (ensemble q χ).PTime (fun _ => 0) := by
  obtain ⟨d,hd⟩ := exists_public_bound h
  obtain ⟨Q,hQ,heQ⟩ := h.2.2.2.2.1
  obtain ⟨S,hS,heS⟩ := h.2.2.2.2.2
  have hq := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hs := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hS
  let F := ensemble q χ
  have hb (n : ℕ) : F.t n+1 ≤ (n+2)^d := by have h' := hd n; unfold commonBudget at h'; exact (Nat.le_add_left _ _).trans h'
  have hTPoly : Poly (fun w : Str => List.replicate (F.t w.length) true) := by
    have hFun : runUnaryClock d Q S = fun w => List.replicate (F.t w.length) true := by
      funext w
      unfold runUnaryClock
      rw [uniParams_exact Q S q χ heQ heS]
      dsimp only
      rw [capClock_eq _ _ (by rw [publicClock_length]; exact (Nat.le_succ _).trans (hb w.length))]
      simp
      rfl
    rw [← hFun]
    exact runUnaryClock_poly d Q S hq hs
  have hPos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ F.t n := by
    have hQp := (h.1 n).pos
    have hsize := Nat.size_pos.mpr hQp
    have hU : 1 ≤ uniformWidth n (q n) := by unfold uniformWidth; omega
    have hM : 1 ≤ sampleCount n := Nat.pow_pos (show 0 < n+2 by omega)
    have hB := Nat.mul_pos (Nat.mul_pos hU hM) hn
    exact hB.trans_le (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hT := ptimeParam_of_cap F.t d (fun n => (Nat.le_succ _).trans (hb n)) hPos hTPoly
  have hLPoly : Poly (fun w : Str => List.replicate (F.ℓ w.length) true) := by
    have hP := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
      (Poly.pair hTPoly (OAI.MetricKMedian.Binary.Automatic.Poly.const [true]))
    simpa [F,ensemble,List.replicate_add] using hP
  have hL := ptimeParam_of_cap F.ℓ d hb (fun n _ => Nat.succ_pos _) hLPoly
  refine ⟨hT,hL,⟨0,by simp⟩,runEnsemble d Q S,raw_poly (runEnsemble_poly d Q S hq hs),?_⟩
  intro n x hx
  have hxlen : x.length = F.t n := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.length_ofFn
  change runEnsemble d Q S (encAdvice n 0 x) = output (q n) (χ n) n x ∧
    (output (q n) (χ n) n x).length = F.t n+1
  refine ⟨?_,output_length _ _ _ _ hxlen⟩
  let packet := encAdvice n 0 x
  have hp : packet = List.replicate n true ++ [false,false] ++ x := by
    simp [packet,encAdvice,HILL.PRG.enc,List.append_assoc]
  have hc : (packet.take n).length = n := by
    rw [hp,List.length_take]
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have hData : packet.drop (n+2) = x := by
    rw [hp,List.drop_left']
    simp
  change runEnsemble d Q S packet = _
  unfold runEnsemble
  dsimp only
  rw [show headerCount packet = n from headerCount_eq n x,uniParams_exact Q S q χ heQ heS, hc,hData]
  have hd' : commonBudget n (q n) (χ n) ≤ (publicClock d (packet.take n)).length := by
    rw [publicClock_length,hc]
    exact hd n
  unfold commonBudget at hd'
  letI : NeZero (q n) := ⟨(h.1 n).ne_zero⟩
  exact runCandidate_eq n (q n) (χ n) _ x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end PPSLattice.LWEPRG

end

section

open QAlgorithms.Complexity 

namespace PPSLattice.HILLBridge

theorem uniformProb_image {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] :
    HILL.PRG.uniformProb (Finset.univ.image f) P =
      (((PMF.uniformOfFintype α).map (fun r => decide (P (f r)))) true).toReal := by
  classical
  unfold HILL.PRG.uniformProb
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf,Finset.card_univ,
    PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · calc
      _ = ∑ a : α, if P (f a) then ((Fintype.card α : ℝ)⁻¹) else 0 := by
        rw [← Finset.sum_filter,Finset.sum_const]
        simp [div_eq_mul_inv]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hp : P (f a) <;> simp [hp,PMF.uniformOfFintype_apply,ENNReal.toReal_inv]
  · intro r hr
    split
    · exact PMF.apply_ne_top _ _
    · simp

end PPSLattice.HILLBridge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000
open QAlgorithms.Complexity

namespace PPSLattice.HILLBridge

private theorem decide_eq_mass {α : Type} [DecidableEq α] (p : PMF α) (y : α) :
    (p.map (fun z => decide (z=y))) true = p y := by
  rw [PMF.map_apply,tsum_eq_single y]
  · simp
  · intro a ha
    simp [ha]

/-- Convert a HILL generator's probability weight at one output word to PMF mass. -/
theorem lawOn_cube_mass (n : ℕ) (g : Str → Str) (y : Str) :
    HILL.PRG.lawOn (Levin2003.cube n) g y = (((AvgPHETH.uniformDist n).map g) y).toReal := by
  have h := uniformProb_image (List.ofFn : (Fin n → Bool) → Str) List.ofFn_injective
    (fun x => g x = y)
  unfold HILL.PRG.lawOn
  change HILL.PRG.uniformProb (Levin2003.cube n) (fun x => g x = y) = _
  rw [Levin2003.cube, h]
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  change (((PMF.uniformOfFintype (Fin n → Bool)).map
    ((fun z : Str => decide (z=y)) ∘ (g ∘ List.ofFn))) true).toReal =
      (((PMF.uniformOfFintype (Fin n → Bool)).map (g ∘ List.ofFn)) y).toReal
  rw [← PMF.map_comp,decide_eq_mass]

noncomputable def acceptLaw (A : HILL.PRG.Adv) (n : ℕ) (a : ℕ → ℕ) (y : Str) : PMF Bool :=
  (AvgPHETH.uniformDist (A.coins n)).map (fun r =>
    decide (A.run (HILL.PRG.encAdvice n (a n) (y++r)) = [true]))

theorem acceptProb_as_pmf (A : HILL.PRG.Adv) (n : ℕ) (a : ℕ → ℕ) (y : Str) :
    HILL.PRG.acceptProb A n a y = ((acceptLaw A n a y) true).toReal := by
  unfold HILL.PRG.acceptProb acceptLaw AvgPHETH.uniformDist
  rw [PMF.map_comp]
  exact uniformProb_image _ List.ofFn_injective _

private theorem bind_sum_support {α : Type} (s : Finset α) (p : PMF α) (q : α → PMF Bool)
    (h : ∀ a ∈ p.support, a ∈ s) :
    ((p.bind q) true).toReal =
      ∑ a ∈ s, (p a).toReal * (q a true).toReal := by
  classical
  rw [PMF.bind_apply,tsum_eq_sum (s := s)]
  · rw [ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro a ha
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro a ha
    have hno : a ∉ p.support := fun ha' => ha (h a ha')
    simp [PMF.mem_support_iff] at hno
    simp [hno]

private theorem cube_uniform_support (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w ∈ Levin2003.cube n := by
  obtain ⟨u,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩

/-- Evaluate the exact HILL advantage as a difference of the corresponding two PMF
experiments. The length hypothesis selects the common finite output space. -/
theorem advantage_as_pmf (A : HILL.PRG.Adv) (a : ℕ → ℕ) (G : HILL.PRG.FunEns) (n : ℕ)
    (hG : ∀ x ∈ Levin2003.cube (G.t n), (G.f (a n) n x).length = G.ℓ n) :
    HILL.PRG.advantage A n a (G.ℓ n) (G.law a n)
      (HILL.PRG.uniformBits (G.ℓ n)) =
      |(((AvgPHETH.uniformDist (G.t n)).bind fun x => acceptLaw A n a (G.f (a n) n x)) true).toReal -
       (((AvgPHETH.uniformDist (G.ℓ n)).bind (acceptLaw A n a)) true).toReal| := by
  let P := (AvgPHETH.uniformDist (G.t n)).map (G.f (a n) n)
  let Q := AvgPHETH.uniformDist (G.ℓ n)
  let s := Levin2003.cube (G.ℓ n)
  have hp (y : Str) (hy : y ∈ P.support) : y ∈ s := by
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hl := hG x (cube_uniform_support _ _ hx)
    let y := G.f (a n) n x
    have h : y.length = G.ℓ n := hl
    have hs : List.ofFn (fun i : Fin y.length => y[i.val]) = y := List.ofFn_getElem
    have hh : y ∈ Levin2003.cube y.length :=
      Finset.mem_image.mpr ⟨fun i : Fin y.length => y[i.val],Finset.mem_univ _,hs⟩
    simpa only [h] using hh
  have hq (y : Str) (hy : y ∈ Q.support) : y ∈ s := cube_uniform_support _ _ hy
  have hP := bind_sum_support s P (acceptLaw A n a) hp
  have hQ := bind_sum_support s Q (acceptLaw A n a) hq
  unfold P at hP
  rw [PMF.bind_map] at hP
  simp only [Function.comp_def] at hP
  rw [hP,hQ,← Finset.sum_sub_distrib]
  unfold HILL.PRG.advantage
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  have h := lawOn_cube_mass (G.t n) (G.f (a n) n) y
  have hu := lawOn_cube_mass (G.ℓ n) id y
  rw [PMF.map_id] at hu
  simp only [HILL.PRG.FunEns.law,HILL.PRG.uniformBits,HILL.PRG.advantage,
    h,hu,acceptProb_as_pmf,sub_mul, P,Q]

end PPSLattice.HILLBridge

end

section

open QAlgorithms.Complexity 

namespace PPSLattice.HILLBridge

theorem uniformFin_bind_mass (d : ℕ) (q : Fin (2^d) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin (2^d))).bind q) true).toReal =
      (∑ i, ((q i) true).toReal)/((2^d : ℕ) : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,PMF.uniformOfFintype_apply,Fintype.card_fin,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

end PPSLattice.HILLBridge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.HybridAverages

private theorem bool_mass_sum (p : PMF Bool) : (p true).toReal+(p false).toReal = 1 := by
  have ht := p.tsum_coe
  rw [tsum_fintype,Fintype.univ_bool] at ht
  simp only [Finset.sum_pair (by decide : true ≠ false)] at ht
  have h := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h
  exact h

theorem bind_true_bool (p : PMF Bool) (q : Bool → PMF Bool) :
    ((p.bind q) true).toReal =
      (p true).toReal*(q true true).toReal + (p false).toReal*(q false true).toReal := by
  rw [PMF.bind_apply,tsum_fintype,Fintype.univ_bool]
  simp only [Finset.sum_pair (by decide : true ≠ false)]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

/-- Use one independent trial from each reference distribution to align the
distinguishing sign without nonuniform advice. When they agree, output a fair bit. -/
noncomputable def align (P Q candidate : PMF Bool) : PMF Bool :=
  P.bind fun a => Q.bind fun b =>
    if a = b then PMF.uniformOfFintype Bool
    else candidate.map (fun x => if a then x else !x)

private theorem not_mass (p : PMF Bool) : (p.map not) true = p false := by
  rw [PMF.map_apply,tsum_fintype,Fintype.univ_bool]
  simp [Finset.sum_pair (by decide : true ≠ false)]

/-- With two reference samples, the signed output gap is the square of the original
gap. An average over polynomially many parameter values therefore cannot cancel. -/
theorem align_gap (P Q : PMF Bool) :
    ((align P Q P) true).toReal - ((align P Q Q) true).toReal =
      ((P true).toReal-(Q true).toReal)^2 := by
  unfold align
  simp only [bind_true_bool]
  have hid (p : PMF Bool) : p.map (fun x : Bool => x) = p := PMF.map_id _
  simp only [Bool.true_eq_false, Bool.false_eq_true, if_false, if_true, hid, not_mass]
  have hP := bool_mass_sum P
  have hQ := bool_mass_sum Q
  have ha : (P false).toReal = 1-(P true).toReal := by linarith
  have hb : (Q false).toReal = 1-(Q true).toReal := by linarith
  rw [ha,hb]
  ring

end PPSLattice.HybridAverages

end

section

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.LWEPRG

open HILL.PRG PPSLattice.HILLBridge

noncomputable def acceptWith (D : Adv) (n c : ℕ) (y : Str) : PMF Bool :=
  (AvgPHETH.uniformDist c).map
    fun bits => decide (D.run (encAdvice n 0 (y++bits)) = [true])

private theorem acceptWith_exact (D : Adv) (n : ℕ) (y : Str) :
    acceptWith D n (D.coins n) y = acceptLaw D n (fun _ => 0) y := rfl

noncomputable def realLaw (F : FunEns) (n : ℕ) : PMF Str :=
  (AvgPHETH.uniformDist (F.t n)).map (F.f 0 n)

noncomputable def idealLaw (F : FunEns) (n : ℕ) : PMF Str :=
  AvgPHETH.uniformDist (F.ℓ n)

/-- Pick a dyadic coin count and align the judge's sign using two independent
reference decisions. Above-budget indices saturate to the budget. -/
noncomputable def signExperiment (F : FunEns) (D : Adv) (n budget : ℕ) (C : PMF Str) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^budget.size))).bind fun i =>
    let c := min i.val budget
    let A := acceptWith D n c
    HybridAverages.align ((realLaw F n).bind A) ((idealLaw F n).bind A)
      (C.bind A)

private theorem square_gap_each (F : FunEns) (D : Adv) (n budget : ℕ) :
    (((signExperiment F D n budget (realLaw F n)) true).toReal -
       ((signExperiment F D n budget (idealLaw F n)) true).toReal) =
      (∑ i : Fin (2^budget.size),
        (((realLaw F n).bind (acceptWith D n (min i.val budget)) true).toReal -
          ((idealLaw F n).bind (acceptWith D n (min i.val budget)) true).toReal)^2) /
        ((2^budget.size:ℕ):ℝ) := by
  unfold signExperiment
  rw [uniformFin_bind_mass,uniformFin_bind_mass,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact HybridAverages.align_gap _ _

/-- A uniform guess of the original HILL judge's coin count retains its squared
gap with inverse-polynomial weight, without assumptions on the other counts. -/
theorem square_gap_le (F : FunEns) (D : Adv) (n budget : ℕ)
    (h : D.coins n ≤ budget)
    (hOut : ∀ x ∈ Levin2003.cube (F.t n), (F.f 0 n x).length=F.ℓ n) :
    (advantage D n (fun _ => 0) (F.ℓ n) (F.law (fun _ => 0) n) (uniformBits (F.ℓ n)))^2 ≤
      ((2^budget.size:ℕ):ℝ) *
        (((signExperiment F D n budget (realLaw F n)) true).toReal -
          ((signExperiment F D n budget (idealLaw F n)) true).toReal) := by
  have hi : D.coins n < 2^budget.size := h.trans_lt (Nat.lt_size_self _)
  let idx : Fin (2^budget.size) := ⟨D.coins n,hi⟩
  let f (i : Fin (2^budget.size)) :=
    (((realLaw F n).bind (acceptWith D n (min i.val budget)) true).toReal-
      ((idealLaw F n).bind (acceptWith D n (min i.val budget)) true).toReal)^2
  have hspot : f idx ≤ ∑ i, f i :=
    Finset.single_le_sum (f:=f) (fun i _ => by unfold f; positivity) (Finset.mem_univ idx)
  have hAdv := advantage_as_pmf D (fun _ => 0) F n hOut
  have he : (advantage D n (fun _ => 0) (F.ℓ n) (F.law (fun _ => 0) n) (uniformBits (F.ℓ n)))^2 = f idx := by
    rw [hAdv,sq_abs]
    unfold f idx realLaw idealLaw
    simp only [Nat.min_eq_left h,acceptWith_exact,PMF.bind_map,Function.comp_def]
    rfl
  rw [he,square_gap_each]
  change f idx ≤ ((2^budget.size:ℕ):ℝ)*((∑ i, f i)/((2^budget.size:ℕ):ℝ))
  have hp : (0:ℝ) < ((2^budget.size:ℕ):ℝ) := by positivity
  exact hspot.trans_eq (by field_simp)

end PPSLattice.LWEPRG

end

section

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.HILLBridge

def pickSign (real ideal challenge tie : Bool) : Bool :=
  if real = ideal then tie else if real then challenge else !challenge

@[fun_prop] theorem poly_pickSign : Poly (fun p : Bool × Bool × Bool × Bool =>
    pickSign p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold pickSign
  have h (a b : Bool) : decide (a = b) = !(a ^^ b) := by cases a <;> cases b <;> decide
  have hx : Poly (fun p : Bool × Bool => xor p.1 p.2) :=
    ⟨OAI.MetricKMedian.Binary.PolyProgram.boolXor⟩
  have ha : Poly (fun p : Bool × Bool × Bool × Bool => (p.1,p.2.1)) := by fun_prop
  have ht : Poly (fun p : Bool × Bool × Bool × Bool => !(p.1 ^^ p.2.1)) :=
    Poly.comp Poly.bool_not (Poly.comp (f := fun x : Bool × Bool => x.1 ^^ x.2) hx ha)
  exact Poly.ite_prop (p := fun p : Bool × Bool × Bool × Bool => p.1=p.2.1)
    (by simpa only [h] using ht) (by fun_prop) (by fun_prop)

theorem pickSign_law (P Q C : PMF Bool) :
    (P.bind fun a => Q.bind fun b => C.bind fun x =>
      (PMF.uniformOfFintype Bool).map (pickSign a b x)) =
      HybridAverages.align P Q C := by
  unfold HybridAverages.align
  congr 1
  funext a
  congr 1
  funext b
  by_cases h : a=b
  · have hf (x : Bool) : pickSign a b x = id := by
      funext tie
      simp [pickSign,h]
    simp only [hf,PMF.map_id,PMF.bind_const,if_pos h]
  · have hf (x : Bool) : pickSign a b x = Function.const Bool (if a then x else !x) := by
      funext tie
      simp [pickSign,h]
    simp only [hf,PMF.map_const,if_neg h]
    rfl

end PPSLattice.HILLBridge

end

section

set_option autoImplicit false
set_option maxHeartbeats 5000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.LWEPRG

open HILL.PRG PPSLattice.HILLBridge

private def oneTrue (w : Str) : Bool := decide (w.length = 1) && w.headD false

private theorem oneTrue_exact (w : Str) : oneTrue w = decide (w = [true]) := by
  cases w with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => cases a <;> rfl
    | cons b ws => simp [oneTrue]

private theorem oneTrue_poly : Poly oneTrue := by
  unfold oneTrue
  have hB : Poly (fun w : Str => decide (w.length = 1)) := by
    have h := Poly.comp (f := fun p : ℕ × ℕ => decide (p.1=p.2)) Poly.nat_eq
      (Poly.pair (Poly.list_length : Poly (List.length : Str → ℕ)) (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
    exact h
  have hHead : Poly (fun w : Str => w.headD false) := by
    simpa only [List.headD_eq_head?_getD] using (Poly.list_head false : Poly (fun w : Str => w.head?.getD false))
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) ⟨PolyProgram.boolAnd⟩ (Poly.pair hB hHead)

def judge (D : Str → Str) (head word coins : Str) (count : ℕ) : Bool :=
  oneTrue (D (head ++ word ++ coins.take count))

theorem judge_poly (D : Str → Str) (hD : Poly D) :
    Poly (fun p : Str × Str × Str × ℕ => judge D p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold judge
  have hT : Poly (fun p : Str × Str × Str × ℕ => p.2.2.1.take p.2.2.2) :=
    takeBits_poly (by fun_prop) (by fun_prop)
  have hH : Poly (fun p : Str × Str × Str × ℕ => p.1++p.2.1) := by fun_prop
  exact Poly.comp (f := oneTrue) oneTrue_poly
    (Poly.comp hD (Poly.comp Poly.list_append (Poly.pair hH hT)))

abbrev JudgeInput := Str × ℕ × ℕ × Str × Str

/-- Native Boolean test with explicit disjoint blocks for the guess, a real
reference seed, the ideal word, and three judge calls. -/
def signMachine (G D : Str → Str) (x : JudgeInput) : Bool :=
  let head := x.1
  let t := x.2.1
  let budget := x.2.2.1
  let challenge := x.2.2.2.1
  let r := x.2.2.2.2
  let c := min (decBin (r.take budget.size)) budget
  let r1 := r.drop budget.size
  let real := G (head ++ r1.take t)
  let r2 := r1.drop t
  let ideal := r2.take (t+1)
  let r3 := r2.drop (t+1)
  let r4 := r3.drop budget
  let r5 := r4.drop budget
  let tie := (r5.drop budget).headD false
  pickSign (judge D head real (r3.take budget) c)
    (judge D head ideal (r4.take budget) c)
    (judge D head challenge (r5.take budget) c) tie

theorem signMachine_poly (G D : Str → Str) (hG : Poly G) (hD : Poly D) :
    Poly (signMachine G D) := by
  unfold signMachine
  dsimp only
  let head (x : JudgeInput) := x.1
  let t (x : JudgeInput) := x.2.1
  let b (x : JudgeInput) := x.2.2.1
  let challenge (x : JudgeInput) := x.2.2.2.1
  let r (x : JudgeInput) := x.2.2.2.2
  let r1 (x : JudgeInput) := (r x).drop (b x).size
  let r2 (x : JudgeInput) := (r1 x).drop (t x)
  let r3 (x : JudgeInput) := (r2 x).drop (t x+1)
  let r4 (x : JudgeInput) := (r3 x).drop (b x)
  let r5 (x : JudgeInput) := (r4 x).drop (b x)
  have hHead : Poly head := Poly.fst
  have ht : Poly t := by unfold t; fun_prop
  have hb : Poly b := by unfold b; fun_prop
  have hCh : Poly challenge := by unfold challenge; fun_prop
  have hr : Poly r := by unfold r; fun_prop
  have hs : Poly (fun x : JudgeInput => (b x).size) := Poly.comp nat_size_poly hb
  have hOne : Poly (fun x : JudgeInput => t x+1) := by fun_prop
  have hr1 : Poly r1 := dropBits_poly hr hs
  have hr2 : Poly r2 := dropBits_poly hr1 ht
  have hr3 : Poly r3 := dropBits_poly hr2 hOne
  have hr4 : Poly r4 := dropBits_poly hr3 hb
  have hr5 : Poly r5 := dropBits_poly hr4 hb
  have hT : Poly (fun x : JudgeInput => ((r5 x).drop (b x)).headD false) := by
    simpa only [List.headD_eq_head?_getD] using Poly.comp (Poly.list_head false) (dropBits_poly hr5 hb)
  have hPick := Poly.comp (f := decBin) PPSLattice.poly_decBin (takeBits_poly hr hs)
  have hNmin : Poly (fun p : ℕ × ℕ => min p.1 p.2) := by
    have hCond : Poly (fun p : ℕ × ℕ => if p.1 ≤ p.2 then p.1 else p.2) :=
      Poly.ite_prop (p := fun p : ℕ × ℕ => p.1 ≤ p.2) Poly.nat_le Poly.fst Poly.snd
    exact ⟨hCond.program.congr _ (fun p => (min_def p.1 p.2).symm)⟩
  have hMin : Poly (fun x : JudgeInput => min (decBin ((r x).take (b x).size)) (b x)) :=
    Poly.comp (f := fun p : ℕ × ℕ => min p.1 p.2) hNmin (Poly.pair hPick hb)
  have hReal : Poly (fun x : JudgeInput => G (head x++(r1 x).take (t x))) :=
    Poly.comp hG (Poly.comp Poly.list_append (Poly.pair hHead (takeBits_poly hr1 ht)))
  have hIdeal := takeBits_poly hr2 hOne
  have hJ {v u : JudgeInput → Str} (hv : Poly v) (hu : Poly u) :
      Poly (fun x : JudgeInput => judge D (head x) (v x) ((u x).take (b x))
        (min (decBin ((r x).take (b x).size)) (b x))) :=
    Poly.comp (f := fun p : Str × Str × Str × ℕ => judge D p.1 p.2.1 p.2.2.1 p.2.2.2) (judge_poly D hD) (Poly.pair hHead (Poly.pair hv (Poly.pair (takeBits_poly hu hb) hMin)))
  exact Poly.comp poly_pickSign
    (Poly.pair (hJ hReal hr3) (Poly.pair (hJ hIdeal hr4) (Poly.pair (hJ hCh hr5) hT)))

theorem signMachine_exact (F : FunEns) (D : Adv) (G : Str → Str)
    (n B : ℕ) (y pick s ideal a b c tie : Str)
    (hp : pick.length = B.size) (hs : s.length = F.t n) (hi : ideal.length = F.t n+1)
    (ha : a.length=B) (hb : b.length=B) (hc : c.length=B)
    (hG : G (encAdvice n 0 s) = F.f 0 n s) :
    let count := min (decBin pick) B
    let run := fun (word tape : Str) =>
      decide (D.run (encAdvice n 0 (word++tape.take count)) = [true])
    signMachine G D.run (encAdvice n 0 [],F.t n,B,y,pick++(s++(ideal++(a++(b++(c++tie)))))) =
      pickSign (run (F.f 0 n s) a) (run ideal b) (run y c) (tie.headD false) := by
  simp only [signMachine,List.take_left' hp,List.drop_left' hp,List.take_left' hs,List.drop_left' hs,
    List.take_left' hi,List.drop_left' hi,List.take_left' ha,List.drop_left' ha,
    List.take_left' hb,List.drop_left' hb,List.take_left' hc,List.drop_left' hc]
  have hh : G (encAdvice n 0 []++s) = F.f 0 n s := by rw [← header_split]; exact hG
  rw [hh]
  have hsHead (z t : Str) : encAdvice n 0 [] ++ z ++ t = encAdvice n 0 (z++t) := by
    rw [header_split n (z++t),List.append_assoc]
  simp only [judge, oneTrue_exact,hsHead]

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4500000
open QAlgorithms.Complexity
namespace PPSLattice.LWEPRG
open HILL.PRG PPSLattice.HILLBridge

theorem fair_append_map {α : Type} (a b : ℕ) (f : Str → α) :
    (AvgPHETH.uniformDist (a+b)).map f =
      (AvgPHETH.uniformDist a).bind fun x =>
        (AvgPHETH.uniformDist b).map fun y => f (x++y) := by
  rw [← GarbRows.uniformDist_bind_append a b,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]

private theorem fair_head :
    (AvgPHETH.uniformDist 1).map (fun w => w.headD false) = PMF.uniformOfFintype Bool := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have he : (fun (w : Str) => w.headD false) ∘ List.ofFn = e := by
    funext r
    simp [e,Equiv.funUnique]
  rw [he,UniformCoins.map_equiv]

private theorem fair_blocks {α : Type} (q t l B : ℕ) (f : Str → α) :
    (AvgPHETH.uniformDist (q+t+l+B+B+B+1)).map f =
      (AvgPHETH.uniformDist q).bind fun p =>
        (AvgPHETH.uniformDist t).bind fun seed =>
          (AvgPHETH.uniformDist l).bind fun i =>
            (AvgPHETH.uniformDist B).bind fun a =>
              (AvgPHETH.uniformDist B).bind fun b =>
                (AvgPHETH.uniformDist B).bind fun c =>
                  (AvgPHETH.uniformDist 1).map fun tie => f (p++(seed++(i++(a++(b++(c++tie)))))) := by
  simp only [Nat.add_assoc,fair_append_map,List.append_assoc]

private theorem judge_extra_random (D : Adv) (n B c : ℕ) (y : Str) (hc : c ≤ B) :
    (AvgPHETH.uniformDist B).map (fun coins =>
        decide (D.run (encAdvice n 0 (y++coins.take c)) = [true])) =
      acceptWith D n c y := by
  change (AvgPHETH.uniformDist B).map
    ((fun coins => decide (D.run (encAdvice n 0 (y++coins)) = [true])) ∘ List.take c) = _
  rw [← PMF.map_comp,HILLBridge.uniformDist_take hc]
  rfl

private theorem sample_sign (D : Adv) (n B c : ℕ) (u v y : Str) (hc : c ≤ B) :
    ((AvgPHETH.uniformDist B).bind fun a =>
      (AvgPHETH.uniformDist B).bind fun b =>
        (AvgPHETH.uniformDist B).bind fun q =>
          (AvgPHETH.uniformDist 1).map fun tie =>
            pickSign (decide (D.run (encAdvice n 0 (u++a.take c))=[true]))
              (decide (D.run (encAdvice n 0 (v++b.take c))=[true]))
              (decide (D.run (encAdvice n 0 (y++q.take c))=[true])) (tie.headD false)) =
      HybridAverages.align (acceptWith D n c u) (acceptWith D n c v) (acceptWith D n c y) := by
  rw [← pickSign_law,← judge_extra_random D n B c u hc,
    ← judge_extra_random D n B c v hc,← judge_extra_random D n B c y hc,← fair_head]
  simp only [PMF.bind_map,PMF.map_comp,Function.comp_def]

/-- Exact acceptance law when the real reference evaluator is called on a
valid seed and every disjoint tape block has its declared width. -/
theorem signMachine_law (F : FunEns) (D : Adv) (G : Str → Str) (n B : ℕ) (y : Str)
    (hOut : F.ℓ n=F.t n+1)
    (hG : ∀ s, s.length=F.t n → G (encAdvice n 0 s) = F.f 0 n s) :
    (AvgPHETH.uniformDist (B.size+F.t n+F.ℓ n+B+B+B+1)).map
      (fun tape => signMachine G D.run (encAdvice n 0 [],F.t n,B,y,tape)) =
      signExperiment F D n B (PMF.pure y) := by
  rw [fair_blocks]
  let E (c : ℕ) := HybridAverages.align
    ((realLaw F n).bind (acceptWith D n c)) ((idealLaw F n).bind (acceptWith D n c)) (acceptWith D n c y)
  calc
    _ = (AvgPHETH.uniformDist B.size).bind (fun p => E (min (decBin p) B)) := by
      apply GarbRows.bind_congr_support
      intro p hp
      let c := min (decBin p) B
      let exec (word coins : Str) := decide (D.run (encAdvice n 0 (word++coins.take c)) = [true])
      have hInner :
          ((AvgPHETH.uniformDist (F.t n)).bind fun s =>
            (AvgPHETH.uniformDist (F.ℓ n)).bind fun i =>
              (AvgPHETH.uniformDist B).bind fun a =>
                (AvgPHETH.uniformDist B).bind fun b =>
                  (AvgPHETH.uniformDist B).bind fun w =>
                    (AvgPHETH.uniformDist 1).map (fun z =>
                      signMachine G D.run (encAdvice n 0 [],F.t n,B,y,p++(s++(i++(a++(b++(w++z)))))))) =
          ((AvgPHETH.uniformDist (F.t n)).bind fun s =>
            (AvgPHETH.uniformDist (F.ℓ n)).bind fun i =>
              HybridAverages.align (acceptWith D n c (F.f 0 n s)) (acceptWith D n c i) (acceptWith D n c y)) := by
        apply GarbRows.bind_congr_support
        intro s hs
        apply GarbRows.bind_congr_support
        intro i hi
        rw [← sample_sign D n B c (F.f 0 n s) i y (min_le_right _ _)]
        apply GarbRows.bind_congr_support
        intro a ha
        apply GarbRows.bind_congr_support
        intro b hb
        apply GarbRows.bind_congr_support
        intro w hw
        congr 1
        funext z
        have hi' : i.length=F.t n+1 := (GarbRows.uniform_length _ _ hi).trans hOut
        exact signMachine_exact F D G n B y p s i a b w z (GarbRows.uniform_length _ _ hp)
          (GarbRows.uniform_length _ _ hs) hi' (GarbRows.uniform_length _ _ ha)
          (GarbRows.uniform_length _ _ hb) (GarbRows.uniform_length _ _ hw)
          (hG s (GarbRows.uniform_length _ _ hs))
      rw [hInner]
      unfold E HybridAverages.align realLaw idealLaw
      simp only [PMF.bind_map,Function.comp_def,PMF.bind_bind]
      congr 1
      funext s
      exact PMF.bind_comm _ _ _
    _ = _ := by
      change (AvgPHETH.uniformDist B.size).bind ((fun j => E (min j B)) ∘ decBin) = _
      rw [← PMF.bind_map,uniform_decBin,PMF.bind_map]
      unfold signExperiment
      simp only [PMF.pure_bind,Function.comp_def,E]

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice.LWEPRG

open scoped ENNReal

private def restrictIndex {small big : ℕ} (h : small ≤ big) :
    Fin small ≃ {j : Fin big // j.val < small} where
  toFun j := ⟨Fin.castLE h j,j.isLt⟩
  invFun j := ⟨j.val.val,j.property⟩
  left_inv j := rfl
  right_inv j := by rcases j with ⟨⟨j,hj⟩,hj'⟩; rfl

private theorem exists_prefix_support {small big : ℕ} [NeZero small] [NeZero big] (h : small ≤ big) :
    ∃ x ∈ ({j : Fin big | j.val < small} : Set (Fin big)),
      x ∈ (PMF.uniformOfFintype (Fin big)).support := by
  refine ⟨Fin.castLE h 0, ?_, ?_⟩
  · exact Fin.isLt (0 : Fin small)
  · exact PMF.mem_support_uniformOfFintype _

private theorem map_apply_injective {α β : Type} (f : α → β) (p : PMF α)
    (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply,tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (hf he).symm)

/-- Truncating a finite uniform index law to an initial interval gives exactly
the smaller uniform law embedded in the same output type. -/
theorem uniformPrefix_filter {small big : ℕ} [NeZero small] [NeZero big] (h : small ≤ big) :
    ((PMF.uniformOfFintype (Fin small)).map (Fin.castLE h)) =
      (PMF.uniformOfFintype (Fin big)).filter {j | j.val < small} (exists_prefix_support h) := by
  classical
  let U : Set (Fin big) := {j | j.val < small}
  have hU : (PMF.uniformOfFintype (Fin big)).toOuterMeasure U = (small : ℝ≥0∞) / big := by
    have hCard : Fintype.card U = small :=
      (Fintype.card_congr (show Fin small ≃ U from restrictIndex h)).symm.trans (Fintype.card_fin small)
    rw [PMF.toOuterMeasure_uniformOfFintype_apply,hCard,Fintype.card_fin]
  have hs : (small:ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne small
  have hb : (big:ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne big
  ext j
  by_cases hj : j.val < small
  · have he : Fin.castLE h ⟨j.val,hj⟩ = j := Fin.ext rfl
    conv_lhs => rw [← he, map_apply_injective _ _ (Fin.castLE_injective h)]
    rw [PMF.filter_apply,Set.indicator_of_mem (show j ∈ U from hj),PMF.uniformOfFintype_apply,
      PMF.uniformOfFintype_apply,Fintype.card_fin,Fintype.card_fin]
    rw [← PMF.toOuterMeasure_apply]
    change (small : ℝ≥0∞)⁻¹ = (big : ℝ≥0∞)⁻¹ * ((PMF.uniformOfFintype (Fin big)).toOuterMeasure U)⁻¹
    rw [hU,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hs) (Or.inl (by finiteness)),inv_inv]
    rw [mul_comm ((small : ℝ≥0∞)⁻¹),← mul_assoc,ENNReal.inv_mul_cancel hb (by finiteness),one_mul]
  · rw [PMF.filter_apply,Set.indicator_of_notMem (show j ∉ U from hj),zero_mul]
    apply (PMF.apply_eq_zero_iff _ _).mpr
    intro hh
    obtain ⟨x,_,hx⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    exact hj (by rw [← hx]; exact x.isLt)

private def suffixIndex {small big : ℕ} (h : small ≤ big) :
    Fin (big-small) ≃ {j : Fin big // ¬ j.val < small} where
  toFun j := ⟨⟨small+j.val, by have hj := j.isLt; omega⟩, by simp⟩
  invFun j := ⟨j.val.val-small,by
    have hj := j.val.isLt
    have hk : small ≤ j.val.val := Nat.le_of_not_gt j.property
    omega⟩
  left_inv j := by apply Fin.ext; exact Nat.add_sub_cancel_left _ _
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hk : small ≤ j.val.val := Nat.le_of_not_gt j.property
    exact Nat.add_sub_of_le hk

private theorem complement_card {small big : ℕ} (h : small ≤ big) :
    let U : Set (Fin big) := {j | j.val < small}
    Fintype.card ↑(Uᶜ) = big-small := by
  classical
  let U : Set (Fin big) := {j | j.val < small}
  exact (Fintype.card_congr (show Fin (big-small) ≃ ↑(Uᶜ) from suffixIndex h)).symm.trans
    (Fintype.card_fin _)

theorem uniformPrefix_approx {small big : ℕ} [NeZero small] [NeZero big] (h : small ≤ big) :
    EventApprox (PMF.uniformOfFintype (Fin big))
      ((PMF.uniformOfFintype (Fin small)).map (Fin.castLE h))
      (ENNReal.ofReal (((big-small : ℕ):ℝ) / big)) := by
  classical
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [uniformPrefix_filter h]
  refine (pmf_filter_event_error _ S {j : Fin big | j.val < small} (exists_prefix_support h)).trans_eq ?_
  rw [PMF.toOuterMeasure_uniformOfFintype_apply,Fintype.card_fin,complement_card h]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast]

theorem uniform_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype β).map fun b => (a,b)) = PMF.uniformOfFintype (α×β) := by
  classical
  ext x
  rw [PMF.bind_apply,tsum_eq_single x.1]
  · rw [show x = (x.1,x.2) by rfl,
      map_apply_injective _ _ (fun _ _ h => (Prod.mk.inj h).2),
      PMF.uniformOfFintype_apply,PMF.uniformOfFintype_apply,PMF.uniformOfFintype_apply,
      Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv] <;> simp
  · intro a ha
    have hz : ((PMF.uniformOfFintype β).map fun b => (a,b)) x = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      intro hh
      obtain ⟨b,_,hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
      exact ha (congrArg Prod.fst hb)
    rw [hz,mul_zero]

/-- An independent quotient recovers a uniform full-block raw preimage of a
uniform residue. Retaining the residue gives the joint law used by LWE. -/
theorem residueLift_joint {R q : ℕ} [NeZero R] [NeZero q] [NeZero (R/q)] :
    let h := Nat.div_mul_le_self R q
    let qpos := Nat.pos_of_ne_zero (NeZero.ne q)
    ((PMF.uniformOfFintype (Fin q)).bind fun a =>
      (PMF.uniformOfFintype (Fin (R/q))).map fun k =>
        ((Fin.castLE h (finProdFinEquiv (k,a)) : Fin R),a)) =
      ((PMF.uniformOfFintype (Fin (R/q*q))).map fun j =>
        (Fin.castLE h j,residueOfFin (R:=R) qpos (Fin.castLE h j))) := by
  dsimp only
  have hMul : NeZero (R/q*q) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let h := Nat.div_mul_le_self R q
  let e : Fin q × Fin (R/q) ≃ Fin (R/q*q) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let f (j : Fin (R/q*q)) := (Fin.castLE h j,residueOfFin
    (R:=R) (Nat.pos_of_ne_zero (NeZero.ne q)) (Fin.castLE h j))
  have hE (v : Fin q × Fin (R/q)) : f (e v) = (Fin.castLE h (finProdFinEquiv (v.2,v.1)),v.1) := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (v.1.val + q*v.2.val) % q = v.1.val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.1.isLt]
  change _ = (PMF.uniformOfFintype (Fin (R/q*q))).map f
  have hx := congrArg (fun d : PMF (Fin q × Fin (R/q)) => (d.map e).map f)
    (uniform_prod (α:=Fin q) (β:=Fin (R/q)))
  change (((PMF.uniformOfFintype (Fin q)).bind fun a =>
    (PMF.uniformOfFintype (Fin (R/q))).map fun b => (a,b)).map e).map f =
      ((PMF.uniformOfFintype (Fin q × Fin (R/q))).map e).map f at hx
  rw [map_uniformOfFintype_equiv e] at hx
  simpa only [PMF.map_bind,PMF.map_comp,Function.comp_def,hE] using hx

/-- A uniform residue together with a freshly sampled uniform quotient changes
the joint raw/preimage law by at most one incomplete modular block. -/
theorem residueLift_approx {R q : ℕ} [NeZero R] [NeZero q] [NeZero (R/q)] :
    let h := Nat.div_mul_le_self R q
    let qpos := Nat.pos_of_ne_zero (NeZero.ne q)
    EventApprox
      ((PMF.uniformOfFintype (Fin R)).map fun x => (x,residueOfFin (R:=R) qpos x))
      ((PMF.uniformOfFintype (Fin q)).bind fun a =>
        (PMF.uniformOfFintype (Fin (R/q))).map fun k =>
          ((Fin.castLE h (finProdFinEquiv (k,a)) : Fin R),a))
      (ENNReal.ofReal (((R%q : ℕ):ℝ) / R)) := by
  dsimp only
  have hMul : NeZero (R/q*q) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  rw [residueLift_joint]
  have hEq : R-R/q*q = R%q := by
    have h := Nat.div_add_mod R q
    rw [Nat.mul_comm q] at h
    omega
  simpa only [PMF.map_comp,Function.comp_def,hEq] using
    (uniformPrefix_approx (Nat.div_mul_le_self R q)).map
      (fun x => (x,residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne q)) x))

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- Restrict a vector to the indicated prefix of its coordinates. -/
def vecPrefix {α : Type} {m M : ℕ} (h : m ≤ M) (x : Fin M → α) : Fin m → α :=
  fun j => x (Fin.castLE h j)

theorem iidVec_prefix {α : Type} (p : PMF α) {m M : ℕ} (h : m ≤ M) :
    (iidVec p M).map (vecPrefix h) = iidVec p m := by
  induction m generalizing M with
  | zero =>
    have he : vecPrefix h = Function.const (Fin M → α) Fin.elim0 := by
      funext v j
      exact Fin.elim0 j
    rw [he, PMF.map_const]
    rfl
  | succ m ih =>
    cases M with
    | zero => omega
    | succ M =>
      rw [iidVec, iidVec, PMF.map_bind]
      congr 1
      funext a
      rw [PMF.map_comp]
      have h' : m ≤ M := Nat.le_of_succ_le_succ h
      have he : (vecPrefix h : (Fin (M+1) → α) → Fin (m+1) → α) ∘ Fin.cons a =
          Fin.cons a ∘ (vecPrefix h' : (Fin M → α) → Fin m → α) := by
        funext v j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [vecPrefix]
        · simp [vecPrefix, Fin.castLE_succ]
      rw [he, ← PMF.map_comp, ih h']

theorem iidVec_map_each {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun xs i => f (xs i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    rw [iidVec, iidVec, PMF.pure_map]
    congr 1
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    rw [iidVec, iidVec, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    rw [PMF.map_comp]
    have he : ((fun xs : Fin (n+1) → α => fun i => f (xs i)) ∘ Fin.cons a) =
        Fin.cons (f a) ∘ (fun xs : Fin n → α => fun i => f (xs i)) := by
      funext v j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [he, ← PMF.map_comp, ih]
    rfl

def matColPrefix {α : Type} {n m M : ℕ} (h : m ≤ M)
    (A : Matrix (Fin n) (Fin M) α) : Matrix (Fin n) (Fin m) α :=
  Matrix.of fun i => vecPrefix h (A i)

theorem uniformMat_colPrefix (q n m M : ℕ) (h : m ≤ M) :
    (uniformMat q n M).map (matColPrefix h) = uniformMat q n m := by
  unfold uniformMat
  rw [PMF.map_comp]
  have he : (matColPrefix h : Matrix (Fin n) (Fin M) (ZMod q) → Matrix (Fin n) (Fin m) (ZMod q)) ∘ Matrix.of =
      Matrix.of ∘ (fun A : Fin n → Fin M → ZMod q => fun i => vecPrefix h (A i)) := rfl
  rw [he, ← PMF.map_comp, iidVec_map_each, iidVec_prefix]

def lweColPrefix {q n m M : ℕ} (h : m ≤ M)
    (x : Matrix (Fin n) (Fin M) (ZMod q) × (Fin M → ZMod q)) :
      Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q) :=
  (matColPrefix h x.1, vecPrefix h x.2)

/-- Either LWE experiment with more sample columns has the exact smaller
experiment as the marginal on its leading columns. The secret remains shared. -/
theorem lweSample_colPrefix (q n m M : ℕ) (χ : ℝ) (real : Bool) (h : m ≤ M) :
    (lweSample q n M χ real).map (lweColPrefix h) = lweSample q n m χ real := by
  unfold lweSample
  rw [← uniformMat_colPrefix q n m M h, PMF.map_bind, PMF.bind_map]
  congr 1
  funext A
  cases real with
  | false =>
    simp only [Bool.false_eq_true, if_false, Function.comp_def, PMF.map_comp, lweColPrefix]
    rw [show (fun b : Fin M → ZMod q => (matColPrefix h A,vecPrefix h b)) =
      (fun b => (matColPrefix h A,b)) ∘ vecPrefix h from rfl, ← PMF.map_comp, iidVec_prefix]
  | true =>
    simp only [if_true, Function.comp_def, PMF.map_comp, PMF.map_bind, lweColPrefix]
    congr 1
    funext s
    have he :
        (fun e : Fin M → ZMod q => (matColPrefix h A, vecPrefix h (fun j => (∑ i, s i * A i j)+e j))) =
          (fun e => (matColPrefix h A, fun j => (∑ i, s i * matColPrefix h A i j)+e j)) ∘ vecPrefix h := rfl
    rw [he, ← PMF.map_comp, iidVec_prefix]

end PPSLattice

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace PPSLattice.LWEPRG

open scoped ENNReal

abbrev MatrixIdx (a b : ℕ) (T : Type) := Fin a → Fin b → T

private def splitUp {a b : ℕ} {R Q : Type} (x : MatrixIdx a b (R×Q)) :
    MatrixIdx a b R × MatrixIdx a b Q := (fun i j => (x i j).1,fun i j => (x i j).2)

def liftMatrix {R q a b : ℕ} (r : MatrixIdx a b (Fin q))
    (k : MatrixIdx a b (Fin (R/q))) : MatrixIdx a b (Fin R) :=
  fun i j => Fin.castLE (Nat.div_mul_le_self R q) (finProdFinEquiv (k i j,r i j))

theorem liftMatrix_val {R q a b : ℕ} (r : MatrixIdx a b (Fin q))
    (k : MatrixIdx a b (Fin (R/q))) (i : Fin a) (j : Fin b) :
    (liftMatrix r k i j).val = (r i j).val+q*(k i j).val := rfl

noncomputable def uniformRawMatrix (R a b : ℕ) [NeZero R] : PMF (MatrixIdx a b (Fin R)) :=
  PMF.uniformOfFintype (MatrixIdx a b (Fin R))

private theorem iidVec_pointwise_map {R S : Type} (A : PMF R) (f : R → S) (a b : ℕ) :
    (iidVec (iidVec A b) a).map (fun v : MatrixIdx a b R => fun i j => f (v i j)) =
        iidVec (iidVec (A.map f) b) a := by
  rw [← iidVec_map_each A f b]
  exact iidVec_map_each (iidVec A b) (fun v : Fin b → R => fun j => f (v j)) a

theorem iidVec_uniform_matrix (R : Type) [Fintype R] [Nonempty R] (a b : ℕ) :
    iidVec (iidVec (PMF.uniformOfFintype R) b) a =
      PMF.uniformOfFintype (MatrixIdx a b R) := by
  rw [iidVec_uniformOfFintype,iidVec_uniformOfFintype]

private theorem jointUniform_matrix {a b : ℕ} {R Q : Type}
    [Fintype R] [Fintype Q] [Nonempty R] [Nonempty Q] :
    ((PMF.uniformOfFintype (MatrixIdx a b R)).bind fun r =>
      (PMF.uniformOfFintype (MatrixIdx a b Q)).map fun q =>
        (fun i j => (r i j,q i j) : MatrixIdx a b (R×Q))) =
      PMF.uniformOfFintype (MatrixIdx a b (R×Q)) := by
  let e : MatrixIdx a b R × MatrixIdx a b Q ≃ MatrixIdx a b (R×Q) := {
    toFun := fun p i j => (p.1 i j,p.2 i j)
    invFun := splitUp
    left_inv := fun _ => rfl
    right_inv := fun f => funext fun i => funext fun j => Prod.eta _ }
  have hp := congrArg (fun p : PMF (MatrixIdx a b R × MatrixIdx a b Q) => p.map e)
    (uniform_prod (α:=MatrixIdx a b R) (β:=MatrixIdx a b Q))
  rw [map_uniformOfFintype_equiv e] at hp
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def] at hp
  exact hp

/-- A whole public matrix may be reconstructed from uniform residues and
independent quotients with an additive incomplete-block loss per entry. -/
theorem residueLift_matrix_approx (R q a b : ℕ) [NeZero R] [NeZero q] [NeZero (R/q)] :
    let qpos := Nat.pos_of_ne_zero (NeZero.ne q)
    EventApprox
      ((uniformRawMatrix R a b).map fun r => (r,fun i j => residueOfFin (R:=R) qpos (r i j)))
      ((uniformRawMatrix q a b).bind fun r =>
        (uniformRawMatrix (R/q) a b).map fun k => (liftMatrix r k,r))
      (((a*b : ℕ):ℝ≥0∞)*ENNReal.ofReal (((R%q : ℕ):ℝ) / R)) := by
  let hMul : NeZero (R/q*q) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let qpos := Nat.pos_of_ne_zero (NeZero.ne q)
  let ef := ENNReal.ofReal (((R%q : ℕ):ℝ) / R)
  let encode (r : Fin R) := (r,residueOfFin (R:=R) qpos r)
  let lift (p : Fin q × Fin (R/q)) :=
    (Fin.castLE (Nat.div_mul_le_self R q) (finProdFinEquiv (p.2,p.1)),p.1)
  have hL :
      (((PMF.uniformOfFintype (Fin q)).bind fun r =>
        (PMF.uniformOfFintype (Fin (R/q))).map fun k => lift (r,k))) =
        (PMF.uniformOfFintype (Fin q × Fin (R/q))).map lift := by
    rw [← uniform_prod,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def]
  let P := (PMF.uniformOfFintype (Fin R)).map encode
  let Q := (PMF.uniformOfFintype (Fin q × Fin (R/q))).map lift
  have hh : EventApprox P Q ef := by
    unfold Q
    rw [← hL]
    exact residueLift_approx
  have hv := ((hh.iidVec_bound b).iidVec_bound a).map
    (splitUp (a:=a) (b:=b) (R:=Fin R) (Q:=Fin q))
  have h₁ :
      (iidVec (iidVec P b) a).map splitUp =
        (uniformRawMatrix R a b).map (fun r => (r,fun i j => residueOfFin (R:=R) qpos (r i j))) := by
    unfold P
    rw [← iidVec_pointwise_map,PMF.map_comp,iidVec_uniform_matrix]
    rfl
  have h₂ :
      (iidVec (iidVec Q b) a).map splitUp =
        (uniformRawMatrix q a b).bind (fun r =>
          (uniformRawMatrix (R/q) a b).map fun k => (liftMatrix r k,r)) := by
    unfold Q
    rw [← iidVec_pointwise_map,PMF.map_comp,iidVec_uniform_matrix,← jointUniform_matrix,
      PMF.map_bind]
    simp only [uniformRawMatrix,PMF.map_comp,Function.comp_def,splitUp,lift]
    rfl
  rw [h₁,h₂] at hv
  simpa only [Nat.cast_mul,mul_assoc] using hv

/-- Fixed-width low bits of a uniform residue are close to a uniform fair word.
The bound remains valid for arbitrary moduli. -/
theorem responseBits_of_uniform (q k : ℕ) [NeZero q] :
    EventApprox ((uniformZq q).map fun z => AvoidPlast.fixedBits k z.val)
      (AvgPHETH.uniformDist k) (ENNReal.ofReal ((2 : ℝ)^k/q)) := by
  let h : NeZero (2^k) := ⟨by positivity⟩
  let e : Fin q ≃ ZMod q := {
    toFun := fun x => (x.val : ZMod q)
    invFun := fun z => ⟨z.val,ZMod.val_lt z⟩
    left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
    right_inv := ZMod.natCast_zmod_val }
  let M := residueOfFin (R:=q) (q:=2^k) (Nat.pos_of_ne_zero (NeZero.ne (2^k)))
  let f := fun x : Fin (2^k) => AvoidPlast.fixedBits k x.val
  have he : EventApprox ((PMF.uniformOfFintype (Fin q)).map M)
      (PMF.uniformOfFintype (Fin (2^k))) (ENNReal.ofReal ((2 : ℝ)^k/q)) := by
    apply EventApprox.ofReal_error (by positivity)
    intro S
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using uniform_mod_event_error (R:=q) (q:=2^k) S
  have hh := he.map f
  rw [uniformZq_is_uniform,← map_uniformOfFintype_equiv e,PMF.map_comp]
  have hcomp : f ∘ M = (fun z : ZMod q => AvoidPlast.fixedBits k z.val) ∘ e := by
    funext x
    apply List.ext_getElem
    · simp [Function.comp_def,f,AvoidPlast.fixedBits]
    · intro j hj hJ
      have hj' : j < k := by simpa [Function.comp_def,f,AvoidPlast.fixedBits] using hj
      have hx : (e x).val = x.val := ZMod.val_natCast_of_lt x.isLt
      simp only [Function.comp_apply,f,hx,M,residueOfFin,AvoidPlast.fixedBits,List.getElem_map,
        List.getElem_range,Nat.testBit_mod_two_pow,decide_eq_true hj',Bool.true_and]
  rw [PMF.map_comp,hcomp] at hh
  convert hh using 1
  unfold AvgPHETH.uniformDist
  rw [← map_uniformOfFintype_equiv (wordSeedEquiv k),PMF.map_comp]
  congr 1
  funext bits
  apply List.ext_getElem
  · simp [Function.comp_def,f,AvoidPlast.fixedBits]
  · intro j hj hJ
    have hi : j < k := by simpa using hj
    simp only [Function.comp_apply,f,AvoidPlast.fixedBits,List.getElem_ofFn,List.getElem_map,List.getElem_range]
    change bits ⟨j,hi⟩ = (Word.value (List.ofFn bits)).testBit j
    simp [wordValue_testBit,hi]

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4500000
open QAlgorithms.Complexity

namespace PPSLattice.LWEPRG

open scoped ENNReal

def zmEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun x := (x.val : ZMod q)
  invFun z := ⟨z.val,ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

def residueMatrix {q n m : ℕ} [NeZero q] (A : MatrixIdx n m (Fin q)) :
    Matrix (Fin n) (Fin m) (ZMod q) := Matrix.of fun i j => zmEquiv q (A i j)

def finMatrix {q n m : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    MatrixIdx n m (Fin q) := fun i j => (zmEquiv q).symm (A i j)

private theorem fin_residue_matrix {q n m : ℕ} [NeZero q] (A : MatrixIdx n m (Fin q)) :
    finMatrix (residueMatrix A) = A := by
  funext i j
  exact (zmEquiv q).symm_apply_apply (A i j)

private theorem uniform_residue_matrix (q n m : ℕ) [NeZero q] :
    (uniformRawMatrix q n m).map residueMatrix = uniformMat q n m := by
  let e : MatrixIdx n m (Fin q) ≃ Matrix (Fin n) (Fin m) (ZMod q) := {
    toFun := residueMatrix
    invFun := finMatrix
    left_inv := fin_residue_matrix
    right_inv := fun A => by
      ext i j
      exact (zmEquiv q).apply_symm_apply (A i j) }
  rw [uniformMat_is_uniform]
  exact map_uniformOfFintype_equiv e

noncomputable def realResponses {q n m : ℕ}
    (S : PMF (Fin n → ZMod q)) (E : PMF (Fin m → ZMod q))
    (A : Matrix (Fin n) (Fin m) (ZMod q)) : PMF (Fin m → ZMod q) :=
  S.bind fun s => E.map fun z j => (∑ i, s i * A i j) + z j

noncomputable def attachResponses {R q n m : ℕ} [NeZero q]
    (P : PMF (MatrixIdx n m (Fin R) × MatrixIdx n m (Fin q)))
    (response : Matrix (Fin n) (Fin m) (ZMod q) → PMF (Fin m → ZMod q)) :
    PMF (MatrixIdx n m (Fin R) × (Fin m → ZMod q)) :=
  P.bind fun pair => (response (residueMatrix pair.2)).map (fun y => (pair.1,y))

/-- Raw tape and residues of the matrix in the deterministic generator. -/
noncomputable def matrixRawLaw (R q n m : ℕ) [NeZero R] [NeZero q] :
    PMF (MatrixIdx n m (Fin R) × MatrixIdx n m (Fin q)) :=
  (uniformRawMatrix R n m).map fun r =>
    (r,fun i j => residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne q)) (r i j))

/-- Lift the public matrix by independent bounded quotients while retaining
the actual LWE challenge vector. The raw values decode back to that matrix. -/
noncomputable def liftedChallenge (R q n m : ℕ) [NeZero R] [NeZero q] [NeZero (R/q)]
    (σ : ℝ) (real : Bool) : PMF (MatrixIdx n m (Fin R) × (Fin m → ZMod q)) :=
  (lweSample q n m σ real).bind fun ab =>
    (uniformRawMatrix (R/q) n m).map fun quot => (liftMatrix (finMatrix ab.1) quot,ab.2)

theorem liftedChallenge_eq (R q n m : ℕ) [NeZero R] [NeZero q] [NeZero (R/q)]
    (σ : ℝ) (real : Bool) :
    let C := (uniformRawMatrix q n m).bind fun r =>
      (uniformRawMatrix (R/q) n m).map fun quot => (liftMatrix r quot,r)
    let V := fun (A : Matrix (Fin n) (Fin m) (ZMod q)) => if real then
      realResponses (iidVec (uniformZq q) n) (iidVec (dGaussZq q σ) m) A
      else iidVec (uniformZq q) m
    liftedChallenge R q n m σ real = attachResponses C V := by
  dsimp only
  unfold liftedChallenge attachResponses
  unfold lweSample
  rw [← uniform_residue_matrix q n m]
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def,realResponses]
  congr 1
  funext A
  simp only [fin_residue_matrix]
  simp only [PMF.map,Function.comp_def]
  exact PMF.bind_comm _ _ _

/-- Compare the generator with a lifted exact real LWE challenge. The generator
uses fair raw blocks and possibly approximate secret/error kernels. -/
theorem retainedReal_approx (R q n m : ℕ) [NeZero R] [NeZero q] [NeZero (R/q)]
    (σ : ℝ) (S : PMF (Fin n → ZMod q)) (E : PMF (Fin m → ZMod q)) (es ee : ℝ≥0∞)
    (hS : EventApprox S (iidVec (uniformZq q) n) es)
    (hE : EventApprox E (iidVec (dGaussZq q σ) m) ee) :
    EventApprox (attachResponses (matrixRawLaw R q n m) (realResponses S E))
      (liftedChallenge R q n m σ true)
      (((n*m : ℕ):ℝ≥0∞)*ENNReal.ofReal (((R%q : ℕ):ℝ) / R)+(es+ee)) := by
  rw [liftedChallenge_eq]
  unfold attachResponses matrixRawLaw
  simp only [if_true]
  exact (residueLift_matrix_approx R q n m).bind (fun a =>
    (hS.bind (fun s => hE.map (fun z j => (∑ i, s i * residueMatrix a.2 i j) + z j))).map
      (fun y => (a.1,y)))

/-- In the ideal branch, the exact lifted challenge is close to an independent
uniform raw matrix and uniform residue vector. -/
theorem retainedIdeal_approx (R q n m : ℕ) [NeZero R] [NeZero q] [NeZero (R/q)]
    (σ : ℝ) :
    EventApprox (liftedChallenge R q n m σ false)
      ((uniformRawMatrix R n m).bind fun raw => (iidVec (uniformZq q) m).map fun y => (raw,y))
      (((n*m : ℕ):ℝ≥0∞)*ENNReal.ofReal (((R%q : ℕ):ℝ) / R)) := by
  rw [liftedChallenge_eq]
  unfold attachResponses
  simp only [Bool.false_eq_true,if_false]
  let k := fun (p : MatrixIdx n m (Fin R) × MatrixIdx n m (Fin q)) =>
    (iidVec (uniformZq q) m).map fun y => (p.1,y)
  have h := (residueLift_matrix_approx R q n m).symm.bind_input k
  simpa only [PMF.bind_map,Function.comp_def,k] using h

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace PPSLattice.LWEPRG

open scoped ENNReal

def rawIndex (b : ℕ) (w : Str) : Fin (2^b) :=
  ⟨Word.value w % 2^b,Nat.mod_lt _ (by positivity)⟩

private theorem wordValue_lt (w : Str) : Word.value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp only [Word.value_cons,Bool.toNat_true,Bool.toNat_false,List.length_cons,pow_succ] <;> omega

theorem rawIndex_word (b : ℕ) (w : Str) (hw : w.length=b) :
    AvoidPlast.fixedBits b (rawIndex b w).val = w := by
  have hlt : Word.value w < 2^b := hw ▸ wordValue_lt w
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits,hw]
  · intro i hi h'
    simp only [rawIndex,AvoidPlast.fixedBits,List.getElem_map,List.getElem_range,Nat.mod_eq_of_lt hlt,
      wordValue_testBit,List.getElem?_eq_getElem h',Option.getD_some]

theorem rawIndex_law (b : ℕ) :
    (AvgPHETH.uniformDist b).map (rawIndex b) = PMF.uniformOfFintype (Fin (2^b)) := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have he : rawIndex b ∘ List.ofFn = wordSeedEquiv b := by
    funext xs
    apply Fin.ext
    change Word.value (List.ofFn xs) % 2^b = Word.value (List.ofFn xs)
    exact Nat.mod_eq_of_lt (by simpa using wordValue_lt (List.ofFn xs))
  rw [he,map_uniformOfFintype_equiv]

def matrixWord {b n m : ℕ} (A : MatrixIdx n m (Fin (2^b))) : Str :=
  (List.ofFn fun i => (List.ofFn fun j => AvoidPlast.fixedBits b (A i j).val).flatten).flatten

def responseWord {m : ℕ} (q k : ℕ) (v : Fin m → ZMod q) : Str :=
  (List.ofFn fun j => AvoidPlast.fixedBits k (v j).val).flatten

theorem responseWord_length {m : ℕ} (q k : ℕ) (v : Fin m → ZMod q) :
    (responseWord q k v).length = k*m := by
  unfold responseWord
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append]
    have ht : (List.ofFn fun i : Fin m => AvoidPlast.fixedBits k (v i.succ).val).flatten.length = k*m :=
      ih (Fin.tail v)
    rw [ht]
    simp [AvoidPlast.fixedBits,Nat.mul_succ,Nat.add_comm]

private theorem flatten_blocks_length {m : ℕ} (k : ℕ) (v : Fin m → Str)
    (h : ∀ i, (v i).length=k) : (List.ofFn v).flatten.length = k*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h]
    have ht : (List.ofFn fun i : Fin m => v i.succ).flatten.length = k*m :=
      ih (Fin.tail v) (fun i => h i.succ)
    simp only [ht,Nat.mul_succ,Nat.add_comm]

theorem matrixWord_length {b n m : ℕ} (A : MatrixIdx n m (Fin (2^b))) :
    (matrixWord A).length = b*m*n := by
  apply flatten_blocks_length
  intro i
  apply flatten_blocks_length
  intro j
  simp [AvoidPlast.fixedBits]

private theorem rawRow_eq (b m : ℕ) (w : Str) (hw : w.length=b*m) :
    (List.ofFn fun j => AvoidPlast.fixedBits b
      (sampleFairChunks (rawIndex b) b m w j).val).flatten = w := by
  induction m generalizing w with
  | zero => simp at hw; simp [hw]
  | succ m ih =>
    have hTake : (w.take b).length=b := by rw [List.length_take,Nat.min_eq_left]; rw [hw,Nat.mul_succ]; omega
    have hDrop : (w.drop b).length=b*m := by rw [List.length_drop,hw,Nat.mul_succ,Nat.add_sub_cancel]
    rw [sampleFairChunks,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.cons_zero,Fin.cons_succ,rawIndex_word b _ hTake,ih _ hDrop,List.take_append_drop]

theorem rawMatrix_eq (b n m : ℕ) (w : Str) (hw : w.length=b*m*n) :
    matrixWord (sampleFairChunks (sampleFairChunks (rawIndex b) b m) (b*m) n w) = w := by
  induction n generalizing w with
  | zero => simp at hw; simp [matrixWord,hw]
  | succ n ih =>
    have hTake : (w.take (b*m)).length=b*m := by
      rw [List.length_take,Nat.min_eq_left]; rw [hw,Nat.mul_succ]; omega
    have hDrop : (w.drop (b*m)).length=b*m*n := by rw [List.length_drop,hw,Nat.mul_succ,Nat.add_sub_cancel]
    unfold matrixWord
    rw [sampleFairChunks,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.cons_zero,Fin.cons_succ,rawRow_eq b m _ hTake]
    rw [show (List.ofFn fun i : Fin n =>
      (List.ofFn fun j => AvoidPlast.fixedBits b
        (sampleFairChunks (sampleFairChunks (rawIndex b) b m) (b*m) n (w.drop (b*m)) i j).val).flatten).flatten
        = w.drop (b*m) from ih _ hDrop]
    exact List.take_append_drop _ _

theorem uniformRawMatrix_decode (b n m : ℕ) :
    (AvgPHETH.uniformDist (b*m*n)).map
      (sampleFairChunks (sampleFairChunks (rawIndex b) b m) (b*m) n) =
      uniformRawMatrix (2^b) n m := by
  rw [sampleFairChunks_law,sampleFairChunks_law,rawIndex_law]
  exact iidVec_uniform_matrix _ _ _

theorem matrixWord_uniform (b n m : ℕ) :
    (uniformRawMatrix (2^b) n m).map matrixWord = AvgPHETH.uniformDist (b*m*n) := by
  rw [← uniformRawMatrix_decode,PMF.map_comp]
  let f := matrixWord ∘ (sampleFairChunks (sampleFairChunks (rawIndex b) b m) (b*m) n)
  have he : ∀ w ∈ (AvgPHETH.uniformDist (b*m*n)).support, f w = id w := by
    intro w hw
    exact rawMatrix_eq b n m w (uniformDist_support_length _ hw)
  change ((AvgPHETH.uniformDist (b*m*n)).map f) = _
  conv_rhs => rw [← PMF.map_id (AvgPHETH.uniformDist (b*m*n))]
  ext w
  simp only [PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ (AvgPHETH.uniformDist (b*m*n)).support
  · rw [he x hx]
  · have hn := (PMF.apply_eq_zero_iff _ _).mpr hx
    by_cases hf : f x = w <;> by_cases hi : id x = w <;> simp [hf,hi,hn]

private theorem uniformBlocks_flatten (k m : ℕ) :
    (iidVec (AvgPHETH.uniformDist k) m).map (fun v => (List.ofFn v).flatten) =
      AvgPHETH.uniformDist (k*m) := by
  induction m with
  | zero => simp [iidVec,uniformDist_zero,PMF.pure_map]
  | succ m ih =>
    rw [iidVec,PMF.map_bind,Nat.mul_succ,Nat.add_comm (k*m),← uniformDist_append]
    congr 1
    funext hd
    rw [PMF.map_comp]
    have hF : (fun v : Fin (m+1) → Str => (List.ofFn v).flatten) ∘ Fin.cons hd =
        (hd ++ ·) ∘ fun v => (List.ofFn v).flatten := by
      funext v
      simp [Function.comp_def,List.ofFn_succ]
    rw [hF,← PMF.map_comp,ih]

theorem responseWord_uniform_approx (q k m : ℕ) [NeZero q] :
    EventApprox ((iidVec (uniformZq q) m).map (responseWord q k))
      (AvgPHETH.uniformDist (k*m)) ((m:ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^k/q)) := by
  have h := ((responseBits_of_uniform q k).iidVec_bound m).map (fun v => (List.ofFn v).flatten)
  rw [← iidVec_map_each,PMF.map_comp,uniformBlocks_flatten] at h
  exact h

def packPair (q k : ℕ) {b n m : ℕ}
    (xy : MatrixIdx n m (Fin (2^b)) × (Fin m → ZMod q)) : Str :=
  matrixWord xy.1 ++ responseWord q k xy.2

/-- Encoding a lifted ideal LWE challenge yields a nearly uniform word of
the exact expected length, with no loss proportional to raw matrix bit width. -/
theorem ideal_word_approx (q b k n m : ℕ) [NeZero q] [NeZero (2^b/q)] (σ : ℝ) :
    EventApprox ((liftedChallenge (2^b) q n m σ false).map (packPair q k))
      (AvgPHETH.uniformDist (b*m*n+k*m))
      (((n*m : ℕ):ℝ≥0∞)*ENNReal.ofReal ((((2^b)%q : ℕ):ℝ) / (2:ℝ)^b)
        +(m:ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^k/q)) := by
  have h := (retainedIdeal_approx (2^b) q n m σ).map (packPair q k (b:=b))
  push_cast at h ⊢
  refine h.trans ?_
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,packPair]
  rw [← uniformDist_append,← matrixWord_uniform b n m, PMF.bind_map]
  apply EventApprox.bind_kernel
  intro P
  simpa only [PMF.map_comp,Function.comp_def] using
    (responseWord_uniform_approx q k m).map (matrixWord P ++ ·)

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 3600000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace PPSLattice.LWEPRG

open scoped ENNReal

def quotientTape (q b r : ℕ) [NeZero (2^b/q)] (w : Str) : Fin (2^b/q) :=
  let K := 2^b/q
  ⟨Word.value w % K,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne K))⟩

def quotientMatrix (q b r n m : ℕ) [NeZero (2^b/q)] (w : Str) :
    MatrixIdx n m (Fin (2^b/q)) :=
  sampleFairChunks (sampleFairChunks (quotientTape q b r) r m) (r*m) n w

private theorem quotientTape_approx (q b r : ℕ) [NeZero (2^b/q)] :
    EventApprox ((AvgPHETH.uniformDist r).map (quotientTape q b r))
      (PMF.uniformOfFintype (Fin (2^b/q))) (ENNReal.ofReal (((2^b/q:ℕ):ℝ)/(2:ℝ)^r)) := by
  let R := 2^r
  let K := 2^b/q
  letI : NeZero R := ⟨by unfold R; positivity⟩
  let f (k : Fin R) := residueOfFin (q:=K) (Nat.pos_of_ne_zero (NeZero.ne K)) k
  have hP : (AvgPHETH.uniformDist r).map (quotientTape q b r) =
      (PMF.uniformOfFintype (Fin R)).map f := by
    rw [← rawIndex_law,PMF.map_comp]
    have hf (w : Str) (hw : w.length=r) : (f ∘ rawIndex r) w = quotientTape q b r w := by
      apply Fin.ext
      have hlt : Word.value w < 2^r := by
        conv_lhs => rw [← rawIndex_word r w hw]
        rw [wordValue_fixedBits _ _ (rawIndex r w).isLt]
        exact (rawIndex r w).isLt
      simp [f,rawIndex,quotientTape,residueOfFin,Function.comp_def,Nat.mod_eq_of_lt hlt,K]
    ext x
    simp only [PMF.map_apply]
    apply tsum_congr
    intro w
    by_cases hw : w ∈ (AvgPHETH.uniformDist r).support
    · rw [hf w (uniformDist_support_length _ hw)]
    · have hn := (PMF.apply_eq_zero_iff _ _).mpr hw
      by_cases h₁ : x = quotientTape q b r w <;> by_cases h₂ : x = (f ∘ rawIndex r) w <;>
        simp [h₁,h₂,hn]
  rw [hP]
  apply EventApprox.ofReal_error (by positivity)
  intro U
  simpa only [f,R,Nat.cast_pow,Nat.cast_ofNat] using uniform_mod_event_error (R:=R) (q:=K) U

theorem quotientMatrix_approx (q b r n m : ℕ) [NeZero (2^b/q)] :
    EventApprox ((AvgPHETH.uniformDist (r*m*n)).map (quotientMatrix q b r n m))
      (uniformRawMatrix (2^b/q) n m)
      (((n*m:ℕ):ℝ≥0∞)*ENNReal.ofReal (((2^b/q:ℕ):ℝ)/(2:ℝ)^r)) := by
  unfold quotientMatrix uniformRawMatrix
  rw [sampleFairChunks_law,sampleFairChunks_law,← iidVec_uniform_matrix]
  simpa only [Nat.cast_mul,mul_assoc] using ((quotientTape_approx q b r).iidVec_bound m).iidVec_bound n

/-- Executable finite-coin version of the quotient lift. Its statistical
distance is bounded by the coordinate count times the modular rounding error. -/
noncomputable def liftedChallengeFinite (q b r n m : ℕ) [NeZero q] [NeZero (2^b/q)]
    (σ : ℝ) (real : Bool) : PMF (MatrixIdx n m (Fin (2^b)) × (Fin m → ZMod q)) :=
  (lweSample q n m σ real).bind fun ab =>
    (AvgPHETH.uniformDist (r*m*n)).map fun tape =>
      (liftMatrix (finMatrix ab.1) (quotientMatrix q b r n m tape),ab.2)

theorem liftedChallengeFinite_approx (q b r n m : ℕ) [NeZero q] [NeZero (2^b/q)]
    (σ : ℝ) (real : Bool) :
    EventApprox (liftedChallengeFinite q b r n m σ real) (liftedChallenge (2^b) q n m σ real)
      (((n*m:ℕ):ℝ≥0∞)*ENNReal.ofReal (((2^b/q:ℕ):ℝ)/(2:ℝ)^r)) := by
  unfold liftedChallengeFinite liftedChallenge
  apply EventApprox.bind_kernel
  intro ab
  have h := (quotientMatrix_approx q b r n m).map (fun k => (liftMatrix (finMatrix ab.1) k,ab.2))
  simpa only [PMF.map_comp,Function.comp_def] using h

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 5500000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.LWEPRG

abbrev LiftPlan := ℕ × (Str × Str × Str) × Str × Str
abbrev LiftInput := LiftPlan × Str × Str × Str

private def modulus (x : LiftInput) : ℕ := x.1.1
private def rawClock (x : LiftInput) : Str := x.1.2.1.1
private def valClock (x : LiftInput) : Str := x.1.2.1.2.1
private def ticketClock (x : LiftInput) : Str := x.1.2.1.2.2
private def rowClock (x : LiftInput) : Str := x.1.2.2.1
private def colClock (x : LiftInput) : Str := x.1.2.2.2
private def matrixData (x : LiftInput) : Str := x.2.1
private def vectorData (x : LiftInput) : Str := x.2.2.1
private def coinData (x : LiftInput) : Str := x.2.2.2

@[local fun_prop] private theorem modulus_poly : Poly modulus := by unfold modulus; fun_prop
@[local fun_prop] private theorem rawClock_poly : Poly rawClock := by unfold rawClock; fun_prop
@[local fun_prop] private theorem valClock_poly : Poly valClock := by unfold valClock; fun_prop
@[local fun_prop] private theorem ticketClock_poly : Poly ticketClock := by unfold ticketClock; fun_prop
@[local fun_prop] private theorem rowClock_poly : Poly rowClock := by unfold rowClock; fun_prop
@[local fun_prop] private theorem colClock_poly : Poly colClock := by unfold colClock; fun_prop
@[local fun_prop] private theorem matrixData_poly : Poly matrixData := by unfold matrixData; fun_prop
@[local fun_prop] private theorem vectorData_poly : Poly vectorData := by unfold vectorData; fun_prop
@[local fun_prop] private theorem coinData_poly : Poly coinData := by unfold coinData; fun_prop

private def widthPow (w : Str) : ℕ := Word.value ((w.map (fun _ => false))++[true])

private theorem widthPow_eq (w : Str) : widthPow w = 2^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    unfold widthPow at ih ⊢
    simp only [List.map_cons,List.cons_append,Word.value_cons,Bool.toNat_false,zero_add,List.length_cons,ih,pow_succ]
    omega

private theorem widthPow_poly : Poly widthPow := by
  let zeros (w : Str) := w.map (fun _ => false)
  have hz : Poly zeros := Poly.list_map (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity
  have hp : Poly (fun w => zeros w++[true]) := Poly.comp Poly.list_append
    (Poly.pair hz (OAI.MetricKMedian.Binary.Automatic.Poly.const ([true] : Str)))
  exact Poly.comp (f := Word.value) poly_wordValue hp

abbrev Cell := LiftInput × ℕ × ℕ

private def residue (x : Cell) : ℕ :=
  MatrixResidueCodec.readCell (((modulus x.1,rowClock x.1,colClock x.1,matrixData x.1),x.2.1),x.2.2)

private theorem residue_poly : Poly residue :=
  Poly.comp (f := MatrixResidueCodec.readCell) MatrixResidueCodec.poly_readCell
    (show Poly (fun x : Cell =>
      (((modulus x.1,rowClock x.1,colClock x.1,matrixData x.1),x.2.1),x.2.2)) by fun_prop)

private def quotientCell (x : Cell) : ℕ :=
  let t := (ticketClock x.1).length
  let j := x.2.1*(colClock x.1).length+x.2.2
  let coins := ((coinData x.1).drop (j*t)).take t
  (Word.value coins) % (widthPow (rawClock x.1) / modulus x.1)

private theorem quotientCell_poly : Poly quotientCell := by
  unfold quotientCell
  dsimp only
  have hT : Poly (fun x : Cell => (ticketClock x.1).length) := by fun_prop
  have hStart : Poly (fun x : Cell => (x.2.1*(colClock x.1).length+x.2.2)*(ticketClock x.1).length) := by fun_prop
  have hCoins : Poly (fun x : Cell => coinData x.1) := by fun_prop
  have hW := Poly.comp (f := widthPow) widthPow_poly
    (show Poly (fun x : Cell => rawClock x.1) by fun_prop)
  have hK : Poly (fun x : Cell => widthPow (rawClock x.1) / modulus x.1) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1/p.2) ⟨PolyProgram.natDiv⟩ (Poly.pair hW (by fun_prop))
  exact Poly.comp (f := fun p : ℕ × ℕ => p.1%p.2) poly_mod
    (Poly.pair (Poly.comp poly_wordValue (takeBits_poly (dropBits_poly hCoins hStart) hT)) hK)

private def liftCell (x : Cell) : Str :=
  clockBits (rawClock x.1,residue x + modulus x.1*quotientCell x)

private theorem liftCell_poly : Poly liftCell := by
  have hR : Poly residue := residue_poly
  have hQ : Poly quotientCell := quotientCell_poly
  exact Poly.comp (f := clockBits) poly_clockBits (show Poly (fun x : Cell =>
    (rawClock x.1,residue x+modulus x.1*quotientCell x)) by fun_prop)

private def liftResponse (x : LiftInput × ℕ) : Str :=
  clockBits (valClock x.1,MatrixResidueCodec.readCell
    (((modulus x.1,[false],colClock x.1,vectorData x.1),0),x.2))

private theorem liftResponse_poly : Poly liftResponse := by
  unfold liftResponse
  have hVal := Poly.comp (f := MatrixResidueCodec.readCell) MatrixResidueCodec.poly_readCell
    (show Poly (fun x : LiftInput × ℕ =>
      (((modulus x.1,[false],colClock x.1,vectorData x.1),0),x.2)) by fun_prop)
  exact Poly.comp (f := clockBits) poly_clockBits (Poly.pair (by fun_prop) hVal)

/-- Encode the lifted raw matrix and cropped response using the mission wire
format and the uniform quotient tape. -/
def liftNativeWord (x : LiftInput) : Str :=
  ((List.range (rowClock x).length).flatMap fun i =>
    (List.range (colClock x).length).flatMap fun j => liftCell (x,i,j)) ++
  ((List.range (colClock x).length).flatMap fun j => liftResponse (x,j))

theorem liftNativeWord_poly : Poly liftNativeWord := by
  unfold liftNativeWord
  have hRows : Poly (fun x : LiftInput => List.range (rowClock x).length) :=
    Poly.comp (f := fun w : Str => List.range w.length) Poly.list_indices rowClock_poly
  have hCols : Poly (fun x : LiftInput => List.range (colClock x).length) :=
    Poly.comp (f := fun w : Str => List.range w.length) Poly.list_indices colClock_poly
  have hCols' := Poly.comp (f := fun x : LiftInput => List.range (colClock x).length) hCols
    (Poly.fst : Poly (Prod.fst : LiftInput × ℕ → LiftInput))
  have hCell : Poly (fun p : (LiftInput × ℕ) × ℕ => liftCell (p.1.1,p.1.2,p.2)) :=
    Poly.comp (f := liftCell) liftCell_poly (by fun_prop)
  have hRow := Poly.list_flatMap (f := fun (x : LiftInput × ℕ) j => liftCell (x.1,x.2,j)) hCell hCols'
  have hMat := Poly.list_flatMap
    (f := fun (x : LiftInput) i => (List.range (colClock x).length).flatMap fun j => liftCell (x,i,j)) hRow hRows
  have hVec := Poly.list_flatMap (f := fun (x : LiftInput) j => liftResponse (x,j)) liftResponse_poly hCols
  exact Poly.comp Poly.list_append (Poly.pair hMat hVec)

private theorem readSlot_matrix {α : Type} (f : Str → α) (r n m : ℕ) (w : Str)
    (i : Fin n) (j : Fin m) :
    sampleFairChunks (sampleFairChunks f r m) (r*m) n w i j =
      f (readSlot r w (i.val*m+j.val)) := by
  rw [sampleFairChunks_apply,sampleFairChunks_apply]
  unfold readSlot
  have hj := Nat.mul_le_mul_right r j.isLt
  rw [Nat.succ_mul,Nat.mul_comm m r] at hj
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop]
  congr 3
  ring

private theorem flatMap_range {α : Type} (f : ℕ → List α) (n : ℕ) :
    (List.range n).flatMap f = (List.ofFn fun i : Fin n => f i.val).flatten := by
  unfold List.flatMap
  rw [show (List.range n).map f = List.ofFn fun i : Fin n => f i.val by apply List.ext_getElem <;> simp]

/-- Decode the exact LWE wire, compute the least-significant-bit reconstruction,
and retain the exact quotient sample from the finite fair tape. -/
theorem liftNativeWord_exact {q n m : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (v : Fin m → ZMod q)
    (rc vc tc ns ms coins : Str) [NeZero (2^rc.length/q)]
    (hn : ns.length=n) (hm : ms.length=m) :
    liftNativeWord ((q,(rc,vc,tc),ns,ms),encMat q A,encVec q v,coins) =
      packPair q vc.length
        (liftMatrix (finMatrix A) (quotientMatrix q rc.length tc.length n m coins),v) := by
  let x : LiftInput := ((q,(rc,vc,tc),ns,ms),encMat q A,encVec q v,coins)
  have hRows : (rowClock x).length=n := hn
  have hCols : (colClock x).length=m := hm
  let B : Matrix (Fin 1) (Fin m) (ZMod q) := Matrix.of fun _ j => v j
  have hV : encMat q B = encVec q v := by
    simp [encMat,B,List.ofFn_succ]
    rfl
  change liftNativeWord x = _
  unfold liftNativeWord packPair matrixWord responseWord
  apply congrArg₂ (fun u v : Str => u++v)
  · rw [hRows,flatMap_range]; simp only [hCols,flatMap_range]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    have hr : residue (x,i.val,j.val) = (A i j).val := MatrixResidueCodec.readCell_matrix A ns ms hn hm i j
    have hq :
        quotientCell (x,i.val,j.val) = (quotientMatrix q rc.length tc.length n m coins i j).val := by
      unfold quotientCell quotientMatrix
      rw [readSlot_matrix]
      simp only [quotientTape,readSlot,show (ticketClock x) = tc from rfl,
        show (rawClock x) = rc from rfl,show modulus x = q from rfl,show coinData x = coins from rfl,
        hCols,widthPow_eq]
    unfold liftCell
    rw [hr,hq,liftMatrix_val]
    rfl
  · rw [hCols,flatMap_range]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    unfold liftResponse
    have hRead : MatrixResidueCodec.readCell (((q,[false],ms,encVec q v),0),j.val) = (v j).val := by
      rw [← hV]
      exact MatrixResidueCodec.readCell_matrix B [false] ms rfl hm 0 j
    change clockBits (vc,MatrixResidueCodec.readCell (((q,[false],ms,encVec q v),0),j.val)) = _
    rw [hRead]
    rfl

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 6500000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace PPSLattice.LWEPRG

open scoped ENNReal

private theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hx,zero_mul,zero_mul]

private theorem fair_tape_map {α : Type} (a b c : ℕ) (f : Str → α) :
    (AvgPHETH.uniformDist (a+b+c)).map f =
      (AvgPHETH.uniformDist a).bind (fun x =>
        (AvgPHETH.uniformDist b).bind (fun y =>
          (AvgPHETH.uniformDist c).map (fun z => f (x++(y++z))))) := by
  rw [Nat.add_assoc,← PPSLattice.uniformDist_append,PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp,← PPSLattice.uniformDist_append,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]

private theorem chunks_congr_map {α β : Type} (f : Str → α) (g : Str → β) (h : α → β)
    (k m : ℕ) (word : Str) (hl : word.length = k*m)
    (hEq : ∀ w, w.length=k → h (f w) = g w) :
    (fun j => h (sampleFairChunks f k m word j)) = sampleFairChunks g k m word := by
  induction m generalizing word with
  | zero => funext j; exact Fin.elim0 j
  | succ m ih =>
    have hF : (word.take k).length = k := by
      rw [List.length_take,Nat.min_eq_left]; rw [hl,Nat.mul_succ]; omega
    have hRest : (word.drop k).length = k*m := by
      rw [List.length_drop,hl,Nat.mul_succ,Nat.add_sub_cancel]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [sampleFairChunks,Fin.cons_zero,hEq _ hF]
    · exact congrFun (ih _ hRest) j

private theorem residueIndex_eq (q b : ℕ) [NeZero q] (w : Str) (hw : w.length=b) :
    let qpos := Nat.pos_of_ne_zero (NeZero.ne q)
    ((residueOfFin (R:=2^b) qpos (rawIndex b w)).val : ZMod q) = scalarResidue q w := by
  unfold scalarResidue
  have he : Word.value w < 2^b := by
    conv_lhs => rw [← rawIndex_word b w hw]
    exact (show (rawIndex b w).val < 2^b from (rawIndex b w).isLt) |> fun hh =>
      by rwa [wordValue_fixedBits b _ hh]
  simp [residueOfFin,rawIndex,Nat.mod_eq_of_lt he]

private theorem rawResidue_eq (q b n m : ℕ) [NeZero q] (w : Str) (h : w.length=b*m*n) :
    let decode := sampleFairChunks (sampleFairChunks (rawIndex b) b m) (b*m) n w
    residueMatrix (fun i j => residueOfFin (R:=2^b) (Nat.pos_of_ne_zero (NeZero.ne q)) (decode i j)) =
      Matrix.of (sampleFairChunks (sampleFairChunks (scalarResidue q) b m) (b*m) n w) := by
  dsimp only
  let f := sampleFairChunks (rawIndex b) b m
  let g := sampleFairChunks (scalarResidue q) b m
  let scalar (a : Fin (2^b)) :=
    (((residueOfFin (R:=2^b) (Nat.pos_of_ne_zero (NeZero.ne q)) a).val : ℕ) : ZMod q)
  let hfun := fun v : Fin m → Fin (2^b) => fun j => scalar (v j)
  have he (w : Str) (hw : w.length=b*m) : hfun (f w) = g w :=
    chunks_congr_map (rawIndex b) (scalarResidue q) scalar b m w hw (residueIndex_eq q b)
  ext i j
  exact congrFun (congrFun (chunks_congr_map f g hfun (b*m) n w h he) i) j

/-- The deterministic generator preserves the independent original matrix
bits and uses exactly the requested finite secret and error slots. -/
theorem fullCandidate_raw_law (q σ n : ℕ) [NeZero q] :
    let b := uniformWidth n q
    let m := sampleCount n
    let e := errorWidth n σ
    let S := iidVec ((AvgPHETH.uniformDist b).map (scalarResidue q)) n
    let E := iidVec ((AvgPHETH.uniformDist e).map (scalarErrorResidue q σ (noiseCut n σ) (precision n))) m
    (AvgPHETH.uniformDist (seedWidth n q σ)).map (fullCandidate q σ n) =
      (attachResponses (matrixRawLaw (2^b) q n m) (realResponses S E)).map (packPair q (outputWidth n q)) := by
  let b := uniformWidth n q
  let m := sampleCount n
  let e := errorWidth n σ
  let k := outputWidth n q
  let Q := sampleFairChunks (sampleFairChunks (rawIndex b) b m) (b*m) n
  let S := sampleFairChunks (scalarResidue q) b n
  let E := sampleFairChunks (scalarErrorResidue q σ (noiseCut n σ) (precision n)) e m
  let encode := fun w : MatrixIdx n m (Fin (2^b)) =>
    (w,fun i j => residueOfFin (R:=2^b) (Nat.pos_of_ne_zero (NeZero.ne q)) (w i j))
  have hMat :
      matrixRawLaw (2^b) q n m = ((AvgPHETH.uniformDist (b*m*n)).map Q).map encode := by
    unfold matrixRawLaw
    rw [uniformRawMatrix_decode b n m]
  dsimp only
  rw [hMat,← sampleFairChunks_law,← sampleFairChunks_law]
  unfold attachResponses realResponses
  simp only [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  unfold seedWidth
  dsimp only
  rw [fair_tape_map]
  apply bind_congr_support
  intro a ha
  have hA : a.length=b*m*n := uniformDist_support_length _ ha
  apply bind_congr_support
  intro s hs
  have hS : s.length=b*n := uniformDist_support_length _ hs
  congr 1
  funext z
  have hMatRaw : matrixWord (Q a) = a := rawMatrix_eq b n m a hA
  have hRes := rawResidue_eq q b n m a hA
  unfold fullCandidate packPair responseWord lweFixedSlotSample rawWidth
  dsimp only
  rw [List.take_left' hA,List.drop_left' hA,List.take_left' hS,List.drop_left' hS]
  rw [show matrixWord ((encode (Q a)).1) = a from hMatRaw]
  rw [show residueMatrix (encode (Q a)).2 =
    Matrix.of (sampleFairChunks (sampleFairChunks (scalarResidue q) b m) (b*m) n a) from hRes]

theorem real_word_approx (q σ n : ℕ) [NeZero q]
    [NeZero (2^(uniformWidth n q)/q)] (hσ : 1 ≤ σ) :
    let b := uniformWidth n q
    let m := sampleCount n
    let T := noiseCut n σ
    let r := precision n
    let e := errorWidth n σ
    EventApprox ((AvgPHETH.uniformDist (seedWidth n q σ)).map (fullCandidate q σ n))
      ((liftedChallenge (2^b) q n m σ true).map (packPair q (outputWidth n q)))
      (((n*m : ℕ):ℝ≥0∞)*ENNReal.ofReal ((((2^b)%q : ℕ):ℝ) / (2:ℝ)^b) +
        ((n:ℝ≥0∞)*ENNReal.ofReal ((q : ℝ)/(2:ℝ)^b) +
        (m:ℝ≥0∞)*ENNReal.ofReal (((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^e +
          4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T))) := by
  dsimp only
  rw [fullCandidate_raw_law]
  have hT : 2*σ^2 ≤ noiseCut n σ := by unfold noiseCut; omega
  have hS := (scalarResidue_fair_event_approx q (uniformWidth n q)).iidVec_bound n
  have hE := (scalarErrorResidue_fair_event_approx q σ (noiseCut n σ) (precision n) (errorWidth n σ)
    hσ hT).iidVec_bound (sampleCount n)
  have h := (retainedReal_approx (2^(uniformWidth n q)) q n (sampleCount n) σ _ _ _ _ hS hE).map
    (packPair q (outputWidth n q))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
open scoped BigOperators

namespace PPSLattice
namespace HybridAverages

/-- A signed, uniformly averaged adjacent gap telescopes to the endpoint gap divided
by the number of hybrid positions. -/
theorem adjacent_average (L : ℕ) (A : ℕ → ℝ) :
    (∑ j ∈ Finset.range L, (A (j+1)-A j)) / (L : ℝ) = (A L-A 0) / (L : ℝ) := by
  congr 1
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

/-- Round an arbitrary positive number of positions to a fair-bit sample space at most twice
as large. This supports exact hybrid-index selection with a bounded number of coins. -/
theorem fair_positions_bound (t : ℕ) :
    t+1 ≤ 2^(Nat.clog 2 (t+1)) ∧ 2^(Nat.clog 2 (t+1)) ≤ 2*(t+1) := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  cases he : Nat.clog 2 (t+1) with
  | zero => simp <;> omega
  | succ k =>
    have hk : k < Nat.clog 2 (t+1) := by rw [he]; omega
    have hi := Nat.pow_lt_of_lt_clog hk
    rw [pow_succ]
    omega

/-- Polynomial loss in the number of hybrid positions preserves negligibility. -/
theorem negligible_mul_of_polyBounded {a : ℕ → ℕ} {v : ℕ → ℝ}
    (ha : NoisyOWMPC.PolyBounded a) (hv : NoisyOWMPC.Negligible v) :
    NoisyOWMPC.Negligible (fun n => (a n : ℝ) * v n) := by
  obtain ⟨d,hd⟩ := ha
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hv.1 n), ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := hv.2 (c+2*d) (by positivity)
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq : n+2 ≤ n*n := by nlinarith
  have hda : a n ≤ n^(2*d) := by
    calc
      _ ≤ (n+2)^d := hd n
      _ ≤ (n*n)^d := Nat.pow_le_pow_left hsq d
      _ = _ := by rw [← pow_two, pow_mul]
  have hcast : (a n : ℝ) ≤ (n : ℝ)^(2*d : ℕ) := by exact_mod_cast hda
  calc
    _ ≤ (n : ℝ)^(2*d : ℕ) * (n : ℝ)^(-(c+2*d)) :=
      mul_le_mul hcast (hN n hnN) (hv.1 n) (by positivity)
    _ = (n : ℝ)^((2*d : ℕ) + (-(c+2*d))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
    _ = _ := by push_cast; congr 1; ring

end HybridAverages
end PPSLattice

end

section

set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace PPSLattice.LWEPRG

private theorem ratio_pow_le (x a r : ℕ) (h : x ≤ 2^a) :
    (x:ℝ)/(2:ℝ)^(a+r) ≤ ((2:ℝ)⁻¹)^r := by
  have hp : (0:ℝ) < 2^(a+r) := by positivity
  apply (div_le_iff₀ hp).2
  rw [inv_pow,pow_add]
  calc
    (x:ℝ) ≤ (2:ℝ)^a := by exact_mod_cast h
    _ = ((2:ℝ)^r)⁻¹ * ((2:ℝ)^a * (2:ℝ)^r) := by field_simp

theorem matrix_rate (q n : ℕ) :
    (q:ℝ)/(2:ℝ)^uniformWidth n q ≤ ((2:ℝ)⁻¹)^precision n :=
  ratio_pow_le q q.size (precision n) (Nat.lt_size_self q).le

theorem remainder_rate (q n : ℕ) (hq : 0 < q) :
    (((2^uniformWidth n q % q : ℕ):ℝ))/(2:ℝ)^uniformWidth n q ≤ ((2:ℝ)⁻¹)^precision n :=
  (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt _ hq).le) (by positivity)).trans (matrix_rate q n)

theorem response_rate (q n : ℕ) (h : precision n+1 ≤ q.size) :
    (2:ℝ)^outputWidth n q / (q:ℝ) ≤ ((2:ℝ)⁻¹)^precision n := by
  have hs : 0 < q.size := by omega
  have hq : 0 < q := Nat.size_pos.mp hs
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hi : 2^(q.size-1) ≤ q := Nat.lt_size.mp (by omega)
  have hj : outputWidth n q + precision n = q.size-1 := by unfold outputWidth; omega
  have hPow : ((2:ℝ)^outputWidth n q)*((2:ℝ)^precision n) ≤ q := by
    rw [← pow_add,hj]
    exact_mod_cast hi
  rw [inv_pow]
  apply (div_le_iff₀ hqR).mpr
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^precision n)).mpr hPow

theorem nonempty_quotient (q n : ℕ) (hq : 0 < q) : NeZero (2^uniformWidth n q / q) :=
  ⟨Nat.ne_of_gt (Nat.div_pos (calc
    q ≤ 2^q.size := (Nat.lt_size_self _).le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold uniformWidth; omega)) hq)⟩

theorem gaussian_rate (σ n : ℕ) :
    let T := noiseCut n σ
    let r := precision n
    let e := errorWidth n σ
    ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^e +
      4*(2*(T:ℝ)+1)*((2:ℝ)⁻¹)^r + 4*((2:ℝ)⁻¹)^T ≤
      (1+4*(2*(T:ℝ)+1)+4)*((2:ℝ)⁻¹)^r := by
  let T := noiseCut n σ
  let r := precision n
  let e := errorWidth n σ
  let A := (2*T+1).size+r
  have hA : (gaussianWeights σ T r).sum ≤ 2^A := by
    unfold A
    rw [pow_add]
    exact (gaussianWeights_sum_le σ T r).trans
      (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le)
  have hE : e=A+r := by unfold e A errorWidth r T; omega
  have hTicket : ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^e ≤ ((2:ℝ)⁻¹)^r :=
    hE.symm ▸ ratio_pow_le _ _ _ hA
  have hT : r ≤ T := by unfold T r noiseCut; omega
  have hTail : ((2:ℝ)⁻¹)^T ≤ ((2:ℝ)⁻¹)^r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
  dsimp only
  change ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^e +
      4*(2*(T:ℝ)+1)*((2:ℝ)⁻¹)^r + 4*((2:ℝ)⁻¹)^T ≤
      (1+4*(2*(T:ℝ)+1)+4)*((2:ℝ)⁻¹)^r
  linarith only [hTicket,hTail]

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4700000
open QAlgorithms.Complexity Filter

namespace PPSLattice.LWEPRG

open scoped ENNReal

def approximationLoss (n σ : ℕ) : ℕ :=
  4*n*sampleCount n + n + (10+8*noiseCut n σ)*sampleCount n

theorem approximationLoss_polyBounded (χ : ℕ → ℕ) (hχ : ∃ c, ∀ n, χ n ≤ (n+2)^c) :
    NoisyOWMPC.PolyBounded (fun n => approximationLoss n (χ n)) := by
  obtain ⟨d,hd⟩ := hχ
  refine ⟨2*d+20,?_⟩
  intro n
  let B := n+2
  let k := max (2*d) 2
  have hB : 2 ≤ B := by unfold B; omega
  have hB1 : 1 ≤ B := by omega
  have hP : precision n ≤ B^2 := Nat.pow_le_pow_left
    (Nat.size_le.mpr (Nat.lt_two_pow_self : n+2 < 2^(n+2))) 2
  have hσ2 : (χ n)^2 ≤ B^(2*d) := by
    rw [Nat.mul_comm 2 d,pow_mul]
    exact Nat.pow_le_pow_left (hd n) 2
  have h1 : 1 ≤ B^k := Nat.one_le_pow _ _ (by omega)
  have hT : noiseCut n (χ n) ≤ B^(k+2) := by
    have hS : (χ n)^2 ≤ B^k := hσ2.trans (Nat.pow_le_pow_right hB1 (le_max_left (2*d) 2))
    have hR : precision n ≤ B^k := hP.trans (Nat.pow_le_pow_right hB1 (le_max_right (2*d) 2))
    have h4 : 4 ≤ B^2 := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hB 2)
    have hL : 4*B^k ≤ B^(k+2) := by
      rw [pow_add,Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ h4
    unfold noiseCut
    omega
  let z := B^(k+5)
  have hBz : B ≤ z := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB1 (show 1 ≤ k+5 by omega)
  have hMz : 4*n*sampleCount n ≤ 4*z := by
    unfold sampleCount
    change 4*n*B^2 ≤ 4*z
    have hn := Nat.le_add_right n 2
    have h3 : n*B^2 ≤ B^3 := by
      rw [pow_succ' B 2]
      exact Nat.mul_le_mul_right (B^2) hn
    calc
      4*n*B^2 = 4*(n*B^2) := Nat.mul_assoc _ _ _
      _ ≤ 4*B^3 := Nat.mul_le_mul_left _ h3
      _ ≤ 4*z := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
  have hnz : n ≤ z := (Nat.le_add_right _ _).trans hBz
  have hCut : (10+8*noiseCut n (χ n))*sampleCount n ≤ 18*z := by
    have hz1 : 1 ≤ B^(k+2) := Nat.one_le_pow _ _ (by omega)
    have hU : 10+8*noiseCut n (χ n) ≤ 18*B^(k+2) := by omega
    calc
      _ ≤ (18*B^(k+2))*B^2 := Nat.mul_le_mul_right _ hU
      _ = 18*B^(k+2+2) := by rw [pow_add B (k+2) 2,Nat.mul_assoc]
      _ ≤ 18*z := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
  have hC : 23 ≤ B^5 := (show 23 ≤ (2:ℕ)^5 by decide).trans (Nat.pow_le_pow_left hB 5)
  unfold approximationLoss
  dsimp only
  calc
    _ ≤ 23*z := by omega
    _ ≤ B^5*z := Nat.mul_le_mul_right _ hC
    _ = B^(5+(k+5)) := (pow_add _ _ _).symm
    _ ≤ B^(2*d+20) := Nat.pow_le_pow_right hB1 (by unfold k; omega)

theorem approximationLoss_negligible (χ : ℕ → ℕ) (hχ : ∃ c, ∀ n, χ n ≤ (n+2)^c) :
    NoisyOWMPC.Negligible (fun n => (approximationLoss n (χ n):ℝ)*((2:ℝ)⁻¹)^precision n) :=
  HybridAverages.negligible_mul_of_polyBounded (approximationLoss_polyBounded χ hχ)
    precision_error_negligible

def chosenWordWidth (n q σ : ℕ) := seedWidth n q σ+1

noncomputable def candidateLaw (n q σ : ℕ) (real : Bool) : PMF Str := by
  by_cases h : 0 < q
  · letI : NeZero q := ⟨h.ne'⟩
    letI := nonempty_quotient q n h
    exact (liftedChallengeFinite q (uniformWidth n q) (uniformWidth n q+precision n)
      n (sampleCount n) σ real).map ((List.take (chosenWordWidth n q σ)) ∘ packPair q (outputWidth n q))
  · exact PMF.pure []

theorem candidateLaw_eq (n q σ : ℕ) [NeZero q] [NeZero (2^uniformWidth n q/q)] (real : Bool) :
    candidateLaw n q σ real =
      (liftedChallengeFinite q (uniformWidth n q) (uniformWidth n q+precision n)
        n (sampleCount n) σ real).map ((List.take (chosenWordWidth n q σ)) ∘ packPair q (outputWidth n q)) := by
  unfold candidateLaw
  rw [dif_pos (Nat.pos_of_ne_zero (NeZero.ne q))]

theorem lift_rate (q n : ℕ) :
    (((2^uniformWidth n q/q:ℕ):ℝ)/(2:ℝ)^(uniformWidth n q+precision n)) ≤ ((2:ℝ)⁻¹)^precision n := by
  let b := uniformWidth n q
  let r := precision n
  have hR : ((2^b/q : ℕ):ℝ) ≤ (2:ℝ)^b := by exact_mod_cast Nat.div_le_self (2^b) q
  apply (div_le_iff₀ (show (0:ℝ) < 2^(b+r) by positivity)).mpr
  rw [inv_pow,pow_add]
  exact hR.trans_eq (by change (2:ℝ)^b = ((2:ℝ)^r)⁻¹ * (2^b*2^r); field_simp)

private theorem eventApprox_mono {α : Type} {P Q : PMF α} {a b : ℝ≥0∞}
    (h : EventApprox P Q a) (hLe : a ≤ b) : EventApprox P Q b :=
  fun S => ⟨(h S).1.trans (add_le_add_right hLe _),(h S).2.trans (add_le_add_right hLe _)⟩

private theorem lift_err_bound (q n : ℕ) :
    (((n*sampleCount n : ℕ):ℝ≥0∞)*ENNReal.ofReal
      (((2^uniformWidth n q/q:ℕ):ℝ)/(2:ℝ)^(uniformWidth n q+precision n))) ≤
    ENNReal.ofReal ((n*sampleCount n:ℕ)*((2:ℝ)⁻¹)^precision n) := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (lift_rate q n)) _

/-- Real and ideal experiments are close to the generator and an exact fair
word after applying the finite-coin wire lift. -/
theorem candidateLaw_approx (q σ n : ℕ) [NeZero q] [NeZero (2^uniformWidth n q/q)] (hσ : 1 ≤ σ)
    (hWidth : chosenWordWidth n q σ ≤ fullWidth n q) (hResp : precision n+1 ≤ q.size) :
    let η := ENNReal.ofReal ((approximationLoss n σ:ℝ)*((2:ℝ)⁻¹)^precision n)
    EventApprox ((AvgPHETH.uniformDist (seedWidth n q σ)).map (output q σ n))
      (candidateLaw n q σ true) η ∧
    EventApprox (candidateLaw n q σ false) (AvgPHETH.uniformDist (chosenWordWidth n q σ)) η := by
  let m := sampleCount n
  let b := uniformWidth n q
  let r := precision n
  let T := noiseCut n σ
  let c := ((2:ℝ)⁻¹)^r
  let width := chosenWordWidth n q σ
  let crop := List.take (α:=Bool) width
  let wire := packPair q (outputWidth n q) (b:=b) (n:=n) (m:=m)
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hRem := remainder_rate q n hq
  have hMat := matrix_rate q n
  have hG := gaussian_rate σ n
  have hI := response_rate q n hResp
  have hL := lift_err_bound q n
  let Z := (n*m : ℕ)
  have hT := (real_word_approx q σ n hσ).map crop
  have hF := (ideal_word_approx q b (outputWidth n q) n m (σ:ℝ)).map crop
  have hLift (real : Bool) := ((liftedChallengeFinite_approx q b (b+r) n m (σ:ℝ) real).map wire).map crop
  have hOutput : output q σ n = crop ∘ fullCandidate q σ n := by
    funext w
    have hw : seedWidth n q σ+1 ≤ fullWidth n q := hWidth
    unfold output
    dsimp only
    rw [if_pos hw]
    rfl
  have hU := PPSLattice.uniformDist_take width (fullWidth n q) hWidth
  change (AvgPHETH.uniformDist (fullWidth n q)).map crop = _ at hU
  constructor
  · rw [candidateLaw_eq,hOutput]
    simp only [PMF.map_comp] at hT hLift
    have hx := hT.trans (hLift true).symm
    apply eventApprox_mono hx
    let g := 1+4*(2*(T:ℝ)+1)+4
    have hBound := add_le_add (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hRem) (Z:ℝ≥0∞))
      (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hMat) (n:ℝ≥0∞))
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal hG) (m:ℝ≥0∞)))) hL
    apply hBound.trans
    have hc : 0 ≤ c := by positivity
    have hg : 0 ≤ g := by dsimp [g]; positivity
    have ha : 0 ≤ (Z:ℝ)*c := by positivity
    have hn' : 0 ≤ (n:ℝ)*c := by positivity
    have hk : 0 ≤ (m:ℝ)*(g*c) := by positivity
    rw [← ENNReal.ofReal_natCast Z,← ENNReal.ofReal_natCast n,← ENNReal.ofReal_natCast m,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hn' hk,← ENNReal.ofReal_add ha (by positivity),← ENNReal.ofReal_add (by positivity) ha]
    apply ENNReal.ofReal_le_ofReal
    unfold approximationLoss
    dsimp only [g,Z,m,T,c,r]
    push_cast
    nlinarith only [show 0 ≤ (n:ℝ)*(sampleCount n)*((2:ℝ)⁻¹)^precision n by positivity,
      show 0 ≤ (sampleCount n:ℝ)*((2:ℝ)⁻¹)^precision n by positivity]
  · rw [candidateLaw_eq,← hU]
    simp only [PMF.map_comp] at hF hLift
    apply eventApprox_mono ((hLift false).trans hF)
    apply (add_le_add hL (add_le_add
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hRem) (Z:ℝ≥0∞))
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hI) (m:ℝ≥0∞)))).trans
    have hc : 0 ≤ c := by positivity
    rw [← ENNReal.ofReal_natCast Z,← ENNReal.ofReal_natCast m,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold approximationLoss
    dsimp only [Z,m,T,c,r]
    push_cast
    nlinarith only [show 0 ≤ (n:ℝ)*(sampleCount n)*((2:ℝ)⁻¹)^precision n by positivity,
      show 0 ≤ (n:ℝ)*((2:ℝ)⁻¹)^precision n by positivity,
      show 0 ≤ (sampleCount n:ℝ)*((2:ℝ)⁻¹)^precision n by positivity,
      show 0 ≤ (noiseCut n σ:ℝ)*(sampleCount n)*((2:ℝ)⁻¹)^precision n by positivity]

end PPSLattice.LWEPRG

end

section

open QAlgorithms.Complexity Polynomial

namespace PPSLattice.HILLBridge

def seedCap (d n : ℕ) : ℕ := (n+2)^d

theorem poly_nat_eval_cap (p : ℕ[X]) : ∃ d, ∀ n, p.eval n ≤ seedCap d n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      let m := max a b
      refine ⟨m+1,fun n => ?_⟩
      have h₁ := (ha n).trans (Nat.pow_le_pow_right (show 1 ≤ n+2 by omega) (le_max_left a b))
      have h₂ := (hb n).trans (Nat.pow_le_pow_right (show 1 ≤ n+2 by omega) (le_max_right a b))
      unfold seedCap at h₁ h₂ ⊢
      rw [eval_add,pow_succ]
      have hh := Nat.mul_le_mul_left ((n+2)^m) (show 2 ≤ n+2 by omega)
      dsimp only [m] at hh ⊢
      omega
  | monomial m c =>
      refine ⟨m+c,fun n => ?_⟩
      rw [eval_monomial,seedCap,pow_add]
      rw [mul_comm c]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) m)
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c))

end PPSLattice.HILLBridge

end

section

set_option autoImplicit false
set_option maxHeartbeats 4300000
open QAlgorithms.Complexity Filter Polynomial

namespace PPSLattice.LWEPRG

open scoped ENNReal
open HILL.PRG

theorem signExperiment_bind (F : FunEns) (D : Adv) (n budget : ℕ) (P : PMF Str) :
    (P.bind fun y => signExperiment F D n budget (PMF.pure y)) =
      signExperiment F D n budget P := by
  unfold signExperiment
  rw [PMF.bind_comm P (PMF.uniformOfFintype (Fin (2^budget.size)))]
  congr 1
  funext index
  dsimp only
  let c := min index.val budget
  let R := (realLaw F n).bind (acceptWith D n c)
  let I := (idealLaw F n).bind (acceptWith D n c)
  change (P.bind fun y => HybridAverages.align R I ((PMF.pure y).bind (acceptWith D n c))) =
    HybridAverages.align R I (P.bind (acceptWith D n c))
  simp only [PMF.pure_bind,HybridAverages.align]
  rw [PMF.bind_comm P R]
  congr 1
  funext a
  rw [PMF.bind_comm P I]
  congr 1
  funext b
  by_cases hab : a=b
  · simp [hab]
  · simp only [if_neg hab,PMF.map_bind]

private theorem signExperiment_approx (F : FunEns) (D : Adv) (n budget : ℕ) {P Q : PMF Str}
    {e : ℝ≥0∞} (h : EventApprox P Q e) :
    EventApprox (signExperiment F D n budget P) (signExperiment F D n budget Q) e := by
  rw [← signExperiment_bind,← signExperiment_bind]
  exact h.bind_input _

private theorem eventApprox_true {P Q : PMF Bool} {e : ℝ} (he : 0 ≤ e)
    (h : EventApprox P Q (ENNReal.ofReal e)) :
    |(P true).toReal-(Q true).toReal| ≤ e := by
  have hP := P.apply_ne_top true
  have hQ := Q.apply_ne_top true
  have ht : (P true).toReal ≤ (Q true).toReal+e := by
    have h' := (ENNReal.toReal_le_toReal hP (ENNReal.add_ne_top.mpr ⟨hQ,ENNReal.ofReal_ne_top⟩)).2
      (by simpa only [PMF.toOuterMeasure_apply_singleton] using (h {true}).1)
    simpa only [PMF.bind_pure,ENNReal.toReal_add hQ ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he] using h'
  have hf : (Q true).toReal ≤ (P true).toReal+e := by
    have h' := (ENNReal.toReal_le_toReal hQ (ENNReal.add_ne_top.mpr ⟨hP,ENNReal.ofReal_ne_top⟩)).2
      (by simpa only [PMF.toOuterMeasure_apply_singleton] using (h {true}).2)
    simpa only [PMF.bind_pure,ENNReal.toReal_add hP ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he] using h'
  rw [abs_le]
  constructor <;> linarith

private theorem negligible_add {a b : ℕ → ℝ} (ha : NoisyOWMPC.Negligible a)
    (hb : NoisyOWMPC.Negligible b) : NoisyOWMPC.Negligible (fun n => a n+b n) := by
  refine ⟨fun n => add_nonneg (ha.1 n) (hb.1 n),?_⟩
  intro c hc
  obtain ⟨N,hN⟩ := ha.2 (c+1) (by positivity)
  obtain ⟨M,hM⟩ := hb.2 (c+1) (by positivity)
  refine ⟨max (max N M) 2,fun n hn => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_right (max N M) 2).trans hn
  have hnpos : (0:ℝ) < n := by linarith
  have hN' : N ≤ n := (le_max_left N M).trans ((le_max_left (max N M) 2).trans hn)
  have hM' : M ≤ n := (le_max_right N M).trans ((le_max_left (max N M) 2).trans hn)
  have hg : (n:ℝ)^(-(c+1)) = (n:ℝ)^(-c) / n := by
    rw [show -(c+1) = -c+(-1) by ring,Real.rpow_add hnpos,Real.rpow_neg_one,div_eq_mul_inv]
  have hh : (n:ℝ)^(-c)/n ≤ (n:ℝ)^(-c)/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hn2
  have hA := hN n hN'
  have hB := hM n hM'
  rw [hg] at hA hB
  dsimp only
  linarith

private theorem negligible_square_eventually {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : NoisyOWMPC.Negligible b)
    (h : ∀ᶠ n : ℕ in atTop, (a n)^2 ≤ b n) : HILL.PRG.Negligible a := by
  intro k
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨M,hM⟩ := hb.2 (2*((k:ℝ)+1)) (by positivity)
  refine ⟨max (max N M) 2,fun n hn => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_right (max N M) 2).trans hn
  have hnpos : (0:ℝ) < n := by linarith
  have hN' : N ≤ n := (le_max_left N M).trans ((le_max_left (max N M) 2).trans hn)
  have hM' : M ≤ n := (le_max_right N M).trans ((le_max_left (max N M) 2).trans hn)
  have hg : (n:ℝ)^(-(2*((k:ℝ)+1))) = ((n:ℝ)^(-((k:ℝ)+1)))^2 := by
    rw [← Real.rpow_two,← Real.rpow_mul hnpos.le]
    congr 1
    ring
  have hSq := (hN n hN').trans (hM n hM')
  rw [hg] at hSq
  have hSmall : a n ≤ (n:ℝ)^(-((k:ℝ)+1)) :=
    (sq_le_sq₀ (ha n) (by positivity)).mp hSq
  have hStrict : (n:ℝ)^(-((k:ℝ)+1)) < (n:ℝ)^(-(k:ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  have hNpow : (n:ℝ)^(-(k:ℝ)) = 1/(n:ℝ)^k := by
    rw [Real.rpow_neg hnpos.le,Real.rpow_natCast,one_div]
  exact hSmall.trans_lt (hStrict.trans_eq hNpow)

private theorem budgetWeight_polyBounded (p : ℕ[X]) :
    NoisyOWMPC.PolyBounded (fun n => 2^(p.eval n).size) := by
  obtain ⟨d,hd⟩ := PPSLattice.HILLBridge.poly_nat_eval_cap (2*(p+1))
  exact ⟨d,fun n => (PPSLattice.HILLBridge.two_pow_size_le (p.eval n)).trans (by simpa [PPSLattice.HILLBridge.seedCap] using hd n)⟩

/-- Exact conditional reduction from decision LWE to the uniform one-bit
ensemble. The sole per-adversary obligation is a single exact native LWE
replay of the sign-aligned experiment on the finitely lifted challenge. -/
theorem ensemble_secure_of_exact_replay {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) (hLWE : LWEHard q χ)
    (hM : PolyTimeOn encNat (fun n => encNat (sampleCount n)))
    (hReplay : ∀ D : Adv, ∃ (budget : ℕ[X]) (A : RestrictedDec.Adversary),
      A.Valid ∧ (∀ n, D.coins n ≤ budget.eval n) ∧
      ∀ n real, lweDistProb q χ sampleCount A n real =
        ((signExperiment (ensemble q χ) D n (budget.eval n) (candidateLaw n (q n) (χ n) real)) true).toReal) :
    IsPRG (ensemble q χ) (fun _ => 0) := by
  let F := ensemble q χ
  have hF := ensemble_ptime h
  refine ⟨hF,fun n _ => Nat.lt_succ_self _,?_⟩
  intro D
  obtain ⟨budget,A,ha,hB,hExact⟩ := hReplay D
  let η (n : ℕ) := (approximationLoss n (χ n):ℝ)*((2:ℝ)⁻¹)^precision n
  let Δ (n : ℕ) := |lweDistProb q χ sampleCount A n true - lweDistProb q χ sampleCount A n false|
  let adv (n : ℕ) := advantage D n (fun _ => 0) (F.ℓ n) (F.law (fun _ => 0) n) (uniformBits (F.ℓ n))
  have hη : NoisyOWMPC.Negligible η := approximationLoss_negligible χ h.2.2.1
  have hΔ : NoisyOWMPC.Negligible Δ := hLWE sampleCount hM A ha
  have hβ := budgetWeight_polyBounded budget
  have hErr := HybridAverages.negligible_mul_of_polyBounded hβ
    (negligible_add (negligible_add hη hΔ) hη)
  apply negligible_square_eventually (a:=adv) (fun n => abs_nonneg _) hErr
  filter_upwards [eventually_width_margin hε h] with n hn
  let b := budget.eval n
  have hpos := (h.1 n).pos
  letI : NeZero (q n) := ⟨hpos.ne'⟩
  letI := nonempty_quotient (q n) n hpos
  have hSur := sampleCount_output_surplus n (q n) (χ n) hn
  have hWidth : chosenWordWidth n (q n) (χ n) ≤ fullWidth n (q n) := by
    unfold chosenWordWidth seedWidth fullWidth rawWidth
    dsimp only
    omega
  have hResp : precision n+1 ≤ (q n).size := by omega
  obtain ⟨hR,hI⟩ := candidateLaw_approx (q n) (χ n) n (h.2.1 n) hWidth hResp
  have hR' : EventApprox (realLaw F n) (candidateLaw n (q n) (χ n) true) (ENNReal.ofReal (η n)) := hR
  have hI' : EventApprox (candidateLaw n (q n) (χ n) false) (idealLaw F n) (ENNReal.ofReal (η n)) := hI
  have hre := eventApprox_true (hη.1 n) (signExperiment_approx F D n b hR')
  have him := eventApprox_true (hη.1 n) (signExperiment_approx F D n b hI')
  have hOut : ∀ x ∈ Levin2003.cube (F.t n), (F.f 0 n x).length = F.ℓ n := by
    intro x hx
    have hs : x.length=F.t n := PPSLattice.HILLBridge.length_of_cube (F.t n) x hx
    exact output_length _ _ _ _ hs
  have huge := square_gap_le F D n b (hB n) hOut
  have hred :
      (((signExperiment F D n b (realLaw F n)) true).toReal -
        ((signExperiment F D n b (idealLaw F n)) true).toReal) ≤ η n+Δ n+η n := by
    rw [← hExact n true] at hre
    rw [← hExact n false] at him
    have hRe := (le_abs_self _).trans hre
    have hIm := (le_abs_self _).trans him
    have hDl := le_abs_self (lweDistProb q χ sampleCount A n true - lweDistProb q χ sampleCount A n false)
    change _ ≤ η n+|_ - _|+η n
    linarith only [hRe,hIm,hDl]
  exact huge.trans (mul_le_mul_of_nonneg_left hred (by positivity))

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 4800000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice.LWEPRG

open HILL.PRG PPSLattice.HILLBridge

abbrev ReplayInput := (ℕ × ℕ × ℕ) × ℕ × Str × Str × Str × Str

def quotientWidth (n q : ℕ) : ℕ := uniformWidth n q+precision n

def quotientCount (n q : ℕ) : ℕ := quotientWidth n q*sampleCount n*n

def signCount (F : FunEns) (budget n : ℕ) := budget.size+F.t n+F.ℓ n+budget+budget+budget+1

def replayCore (G D : Str → Str) (x : ReplayInput) : Bool :=
  let (n,q,σ) := x.1
  let B := x.2.1
  let clock := x.2.2.1
  let head := x.2.2.2.1
  let packet := BeyondDS.untup x.2.2.2.2.1
  let coins := x.2.2.2.2.2
  let t := seedWidth n q σ
  let C j := capClock clock j
  let plan : LiftPlan :=
    (q,(C (uniformWidth n q),C (outputWidth n q),C (quotientWidth n q)),C n,C (sampleCount n))
  let lifted := liftNativeWord (plan,packet.getD 0 [],packet.getD 1 [],coins.take (quotientCount n q))
  signMachine G D (head,t,B,lifted.take (t+1),coins.drop (quotientCount n q))

theorem quotientWidth_poly :
    Poly (fun p : ℕ × ℕ => quotientWidth p.1 p.2) := by
  unfold quotientWidth
  have h : Poly (fun p : ℕ × ℕ => precision p.1) := Poly.comp poly_precision Poly.fst
  exact Poly.comp Poly.nat_add (Poly.pair poly_uniformWidth h)

theorem quotientCount_poly :
    Poly (fun p : ℕ × ℕ => quotientCount p.1 p.2) := by
  unfold quotientCount
  have h : Poly (fun p : ℕ × ℕ => sampleCount p.1) := Poly.comp poly_sampleCount Poly.fst
  exact Poly.comp Poly.nat_mul (Poly.pair (Poly.comp Poly.nat_mul (Poly.pair quotientWidth_poly h)) Poly.fst)

theorem replayCore_poly (G D : Str → Str) (hG : Poly G) (hD : Poly D) :
    Poly (replayCore G D) := by
  unfold replayCore
  dsimp only
  let n (x : ReplayInput) := x.1.1
  let q (x : ReplayInput) := x.1.2.1
  let σ (x : ReplayInput) := x.1.2.2
  let B (x : ReplayInput) := x.2.1
  let clock (x : ReplayInput) := x.2.2.1
  let head (x : ReplayInput) := x.2.2.2.1
  let packet (x : ReplayInput) := x.2.2.2.2.1
  let coins (x : ReplayInput) := x.2.2.2.2.2
  have hN : Poly n := by unfold n; fun_prop
  have hQ : Poly q := by unfold q; fun_prop
  have hB : Poly B := by unfold B; fun_prop
  have hClock : Poly clock := by unfold clock; fun_prop
  have hHead : Poly head := by unfold head; fun_prop
  have hPacket : Poly packet := by unfold packet; fun_prop
  have hCoins : Poly coins := by unfold coins; fun_prop
  have hT : Poly (fun x : ReplayInput => seedWidth (n x) (q x) (σ x)) := Poly.comp (f :=
    fun p : ℕ × ℕ × ℕ => seedWidth p.1 p.2.1 p.2.2) poly_seedWidth Poly.fst
  have hT1 : Poly (fun x : ReplayInput => seedWidth (n x) (q x) (σ x)+1) := by fun_prop
  have hUW := Poly.comp poly_uniformWidth (Poly.pair hN hQ)
  have hOW := Poly.comp poly_outputWidth (Poly.pair hN hQ)
  have hQW := Poly.comp quotientWidth_poly (Poly.pair hN hQ)
  have hQC := Poly.comp quotientCount_poly (Poly.pair hN hQ)
  have hM := Poly.comp poly_sampleCount hN
  have hC {f : ReplayInput → ℕ} (hf : Poly f) :
      Poly (fun x : ReplayInput => capClock (clock x) (f x)) :=
    Poly.comp (f := fun p : Str × ℕ => capClock p.1 p.2) capClock_poly (Poly.pair hClock hf)
  have hPlan := Poly.pair hQ (Poly.pair (Poly.pair (hC hUW) (Poly.pair (hC hOW) (hC hQW)))
    (Poly.pair (hC hN) (hC hM)))
  have hField (i : ℕ) := Poly.comp (poly_getD ([]:Str))
    (Poly.pair (Poly.comp poly_untup hPacket) (OAI.MetricKMedian.Binary.Automatic.Poly.const i))
  have hLift := Poly.comp (f := liftNativeWord) liftNativeWord_poly
    (Poly.pair hPlan (Poly.pair (hField 0) (Poly.pair (hField 1) (takeBits_poly hCoins hQC))))
  exact Poly.comp (f := signMachine G D) (signMachine_poly G D hG hD)
    (Poly.pair hHead (Poly.pair hT (Poly.pair hB
      (Poly.pair (takeBits_poly hLift hT1) (dropBits_poly hCoins hQC)))))

def replayStep (Q S G D : Str → Str) (d : ℕ) (B : ℕ[X]) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let frame := fields.getD 0 []
  let input := frame.take (headerCount frame)
  let head := frame ++ [false]
  let b := B.eval input.length
  BeyondDS.tup [[],[replayCore G D (uniParams Q S input,b,publicClock d input,head,fields.getD 2 [],fields.getD 3 [])]]

theorem replayStep_poly (Q S G D : Str → Str) (d : ℕ) (B : ℕ[X])
    (hQ : Poly Q) (hS : Poly S) (hG : Poly G) (hD : Poly D) :
    Poly (replayStep Q S G D d B) := by
  unfold replayStep
  dsimp only
  let fields := BeyondDS.untup
  let frame (w : Str) := (fields w).getD 0 []
  let input (w : Str) := (frame w).take (headerCount (frame w))
  have hField (i : ℕ) : Poly (fun w : Str => (fields w).getD i []) :=
    Poly.comp (poly_getD ([]:Str)) (Poly.pair poly_untup (OAI.MetricKMedian.Binary.Automatic.Poly.const i))
  have hFrame : Poly frame := hField 0
  have hInput : Poly input := takeBits_poly hFrame (Poly.comp headerCount_poly hFrame)
  have hHead : Poly (fun w : Str => frame w++[false]) :=
    Poly.comp Poly.list_append (Poly.pair hFrame (OAI.MetricKMedian.Binary.Automatic.Poly.const [false]))
  have hP := Poly.comp (uniParams_poly Q S hQ hS) hInput
  have hClock := Poly.comp (publicClock_poly d) hInput
  have hB := Poly.comp (poly_eval_fixed B) (Poly.comp Poly.list_length hInput)
  have hs := Poly.comp (f := replayCore G D) (replayCore_poly G D hG hD)
    (Poly.pair hP (Poly.pair hB (Poly.pair hClock (Poly.pair hHead (Poly.pair (hField 2) (hField 3))))))
  have hShape : Poly (fun z : Bool => ([[],[z]] : List Str)) := by fun_prop
  exact Poly.comp (f := BeyondDS.tup) poly_tup (Poly.comp (f := fun z : Bool => ([[],[z]] : List Str)) hShape hs)

end PPSLattice.LWEPRG

end

section

set_option autoImplicit false
set_option maxHeartbeats 6500000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice.LWEPRG

open HILL.PRG PPSLattice.HILLBridge

private theorem head_encNat (n : ℕ) : headerCount (encNat n) = n := by
  induction n with
  | zero => simp [headerCount,encNat,List.findIdx_cons]
  | succ n ih => simpa only [headerCount,encNat,List.replicate_succ,List.cons_append,List.findIdx_cons,
      Bool.not_true,cond_false] using congrArg Nat.succ ih

private theorem input_encNat (n : ℕ) : ((encNat n).take n).length = n := by
  rw [List.length_take,Nat.min_eq_left]
  simp [encNat]

theorem sampleCount_pt : PolyTimeOn encNat (fun n => encNat (sampleCount n)) := by
  let g (w : Str) := encNat (publicClock 2 (w.take (headerCount w))).length
  have hg : Poly g := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (Poly.comp (publicClock_poly 2) (takeBits_poly Poly.identity headerCount_poly))
  refine ⟨g,raw_poly hg,?_⟩
  intro n
  simp only [g,head_encNat,publicClock_length,input_encNat,sampleCount]

private theorem replayCore_exact {n q σ B : ℕ} [NeZero q] [NeZero (2^uniformWidth n q/q)]
    (G D : Str → Str) (clock qa ra : Str) (hBudget : commonBudget n q σ ≤ clock.length)
    (A : Matrix (Fin n) (Fin (sampleCount n)) (ZMod q)) (v : Fin (sampleCount n) → ZMod q)
    (hqa : qa.length = quotientCount n q) :
    let b := uniformWidth n q
    let r := quotientWidth n q
    let m := sampleCount n
    let y := (packPair q (outputWidth n q)
      (liftMatrix (finMatrix A) (quotientMatrix q b r n m qa),v)).take (chosenWordWidth n q σ)
    replayCore G D ((n,q,σ),B,clock,encAdvice n 0 [],BeyondDS.tup [encMat q A,encVec q v],qa++ra) =
      signMachine G D (encAdvice n 0 [],seedWidth n q σ,B,y,ra) := by
  unfold commonBudget at hBudget
  simp only [replayCore, BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    List.take_left' hqa,List.drop_left' hqa]
  have hB : uniformWidth n q ≤ clock.length := by omega
  have hK : outputWidth n q ≤ clock.length := by omega
  have hR : quotientWidth n q ≤ clock.length := by unfold quotientWidth; omega
  have hn : n ≤ clock.length := by omega
  have hm : sampleCount n ≤ clock.length := by omega
  let rc := capClock clock (uniformWidth n q)
  let vc := capClock clock (outputWidth n q)
  let tc := capClock clock (quotientWidth n q)
  let nc := capClock clock n
  let mc := capClock clock (sampleCount n)
  have hb' : rc.length = uniformWidth n q := by unfold rc; rw [capClock_eq _ _ hB,List.length_replicate]
  have hk' : vc.length = outputWidth n q := by unfold vc; rw [capClock_eq _ _ hK,List.length_replicate]
  have hr' : tc.length = quotientWidth n q := by unfold tc; rw [capClock_eq _ _ hR,List.length_replicate]
  have hn' : nc.length=n := by unfold nc; rw [capClock_eq _ _ hn,List.length_replicate]
  have hm' : mc.length=sampleCount n := by unfold mc; rw [capClock_eq _ _ hm,List.length_replicate]
  letI : NeZero (2^rc.length/q) := hb'.symm ▸ ‹NeZero (2^uniformWidth n q/q)›
  have he := liftNativeWord_exact A v rc vc tc nc mc qa hn' hm'
  let f (b k r : ℕ) (inst : NeZero (2^b/q)) :=
    packPair q k (liftMatrix (finMatrix A) (@quotientMatrix q b r n (sampleCount n) inst qa),v)
  have hTrans (b k r : ℕ) (inst : NeZero (2^b/q))
      (hb : b=uniformWidth n q) (hk : k=outputWidth n q) (hr : r=quotientWidth n q) :
      f b k r inst = f (uniformWidth n q) (outputWidth n q) (quotientWidth n q) inferInstance := by
    subst b k r
    rfl
  have hEq := he.trans (hTrans rc.length vc.length tc.length inferInstance hb' hk' hr')
  change signMachine G D (encAdvice n 0 [],seedWidth n q σ,B,
    (liftNativeWord ((q,(rc,vc,tc),nc,mc),encMat q A,encVec q v,qa)).take (seedWidth n q σ+1),ra) = _
  rw [hEq]
  rfl

private theorem replay_activation (Q S G : Str → Str) (D : Adv) (d : ℕ) (B p : ℕ[X])
    (q χ : ℕ → ℕ) (hQ : ∀ n, Q (encNat n) = encBin (q n))
    (hS : ∀ n, S (encNat n) = encBin (χ n)) (n : ℕ) (input : Str)
    (hOne : 1 ≤ p.eval n) :
    let A : RestrictedDec.Adversary := ⟨replayStep Q S G D.run d B,p⟩
    ((A.activate n [] input).map fun x => x.2.headD false) =
      (AvgPHETH.uniformDist (p.eval n)).map (fun bits =>
        replayCore G D.run ((n,q n,χ n),B.eval n,publicClock d ((encNat n).take n),
          encAdvice n 0 [],input,bits)) := by
  dsimp only
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp,PMF.map_comp]
  congr 1
  funext bits
  simp only [Function.comp_apply,replayStep,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,head_encNat]
  rw [uniParams_exact Q S q χ hQ hS,input_encNat]
  have hHead : encNat n ++ [false] = encAdvice n 0 [] := by simp [encNat,encAdvice,HILL.PRG.enc,List.append_assoc]
  rw [hHead,List.take_of_length_le (by simpa using hOne)]
  rfl

private theorem tapeBudget (q χ : ℕ → ℕ) (d : ℕ)
    (h : ∀ n, commonBudget n (q n) (χ n) ≤ (n+2)^d) (B : ℕ[X]) :
    ∃ p : ℕ[X], ∀ n,
      quotientCount n (q n) + signCount (ensemble q χ) (B.eval n) n ≤ p.eval n := by
  let p : ℕ[X] := (X+2)^(d+3)+2*(X+2)^d+4*B+1
  refine ⟨p,fun n => ?_⟩
  have hCap := h n
  unfold commonBudget at hCap
  have hT : seedWidth n (q n) (χ n)+1 ≤ (n+2)^d := by omega
  have hQW : quotientWidth n (q n) ≤ (n+2)^d := by unfold quotientWidth; omega
  have hQC : quotientCount n (q n) ≤ (n+2)^(d+3) := by
    unfold quotientCount sampleCount
    calc
      _ ≤ ((n+2)^d*(n+2)^2)*(n+2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hQW) (Nat.le_add_right _ _)
      _ = (n+2)^(d+2+1) := by rw [pow_add (n+2) (d+2) 1,pow_add (n+2) d 2,pow_one]
      _ = _ := rfl
  have hSize : (B.eval n).size ≤ B.eval n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold signCount ensemble
  dsimp only
  simp only [p,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one]
  omega

private theorem budget_of_hill (D : Adv) : ∃ B : ℕ[X], ∀ n, D.coins n ≤ B.eval n := by
  obtain ⟨c,hc⟩ := D.coinsPoly
  exact ⟨Polynomial.C c*X^c+Polynomial.C c,fun n => by simpa using hc n⟩

/-- Every HILL judge admits one valid mission distinguisher implementing the
finite quotient lift and the sign-aligned experiment on the same public tape. -/
theorem exact_replay {ε : ℝ} {q χ : ℕ → ℕ} (h : LWERegime ε q χ) (D : Adv) :
    ∃ (B : ℕ[X]) (A : RestrictedDec.Adversary), A.Valid ∧ (∀ n, D.coins n ≤ B.eval n) ∧
      ∀ n real, lweDistProb q χ sampleCount A n real =
        ((signExperiment (ensemble q χ) D n (B.eval n) (candidateLaw n (q n) (χ n) real)) true).toReal := by
  obtain ⟨Q,hQ,heQ⟩ := h.2.2.2.2.1
  obtain ⟨S,hS,heS⟩ := h.2.2.2.2.2
  obtain ⟨d,hd⟩ := exists_public_bound h
  obtain ⟨G,hG,heG⟩ := (ensemble_ptime h).2.2.2
  obtain ⟨B,hB⟩ := budget_of_hill D
  obtain ⟨p,hp⟩ := tapeBudget q χ d hd B
  let A : RestrictedDec.Adversary := ⟨replayStep Q S G D.run d B,p⟩
  let hPoly {f : Str → Str} (hf : QAlgorithms.Complexity.PolyTimeComputable f) :=
    PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf
  refine ⟨B,A,raw_poly (replayStep_poly Q S G D.run d B (hPoly hQ) (hPoly hS) (hPoly hG) (hPoly D.polyTime)),
    hB,?_⟩
  intro n real
  have hPrime := (h.1 n).pos
  letI : NeZero (q n) := ⟨hPrime.ne'⟩
  letI := nonempty_quotient (q n) n hPrime
  let F := ensemble q χ
  let budget := B.eval n
  let qc := quotientCount n (q n)
  let sc := signCount F budget n
  let clock := publicClock d ((encNat n).take n)
  let mark := encAdvice n 0 []
  let C (input : Str) (coins : Str) :=
    replayCore G D.run ((n,q n,χ n),budget,clock,mark,input,coins)
  have hClock : commonBudget n (q n) (χ n) ≤ clock.length := by
    unfold clock
    rw [publicClock_length,input_encNat]
    exact hd n
  have hOne : 1 ≤ p.eval n := (show 1 ≤ qc+sc by unfold sc signCount; omega).trans (hp n)
  have hPad (input : Str) (coins : Str) :
      C input (coins.take (qc+sc)) = C input coins := by
    unfold C replayCore
    dsimp only
    have hTake : (coins.take (qc+sc)).take qc = coins.take qc := by
      rw [List.take_take,Nat.min_eq_left (by omega)]
    change signMachine G D.run (mark,F.t n,budget,_,(coins.take (qc+sc)).drop qc) =
      signMachine G D.run (mark,F.t n,budget,_,coins.drop qc)
    rw [hTake,List.drop_take,show qc+sc-qc=sc by omega]
    have hRt (y r : Str) : signMachine G D.run (mark,F.t n,budget,y,r.take sc) =
        signMachine G D.run (mark,F.t n,budget,y,r) := by
      unfold signMachine sc signCount
      simp only [List.take_take,List.drop_take]
      simp only [Nat.min_eq_left (show budget.size ≤ budget.size+F.t n+F.ℓ n+budget+budget+budget+1 by omega)]
      have hF : F.ℓ n = F.t n+1 := rfl
      rw [hF]
      have hPos (k : ℕ) (hk : k ≤ sc) : sc-k+k=sc := by omega
      simp only [Nat.min_eq_left (show F.t n ≤ budget.size+F.t n+(F.t n+1)+budget+budget+budget+1-budget.size by omega)]
      simp only [Nat.min_eq_left (show F.t n+1 ≤
        budget.size+F.t n+(F.t n+1)+budget+budget+budget+1-budget.size-F.t n by omega)]
      simp only [Nat.min_eq_left (show budget ≤
        budget.size+F.t n+(F.t n+1)+budget+budget+budget+1-budget.size-F.t n-(F.t n+1) by omega)]
      simp only [Nat.min_eq_left (show budget ≤
        budget.size+F.t n+(F.t n+1)+budget+budget+budget+1-budget.size-F.t n-(F.t n+1)-budget by omega)]
      simp only [Nat.min_eq_left (show budget ≤
        budget.size+F.t n+(F.t n+1)+budget+budget+budget+1-budget.size-F.t n-(F.t n+1)-budget-budget by omega)]
      rw [show budget.size+F.t n+(F.t n+1)+budget+budget+budget+1-
        budget.size-F.t n-(F.t n+1)-budget-budget-budget = 1 by omega]
      generalize (((((r.drop budget.size).drop (F.t n)).drop (F.t n+1)).drop budget).drop budget).drop budget = z
      cases z <;> rfl
    exact hRt _ (coins.drop qc)
  have hRun (a : Matrix (Fin n) (Fin (sampleCount n)) (ZMod (q n)))
      (v : Fin (sampleCount n) → ZMod (q n)) :
      ((A.activate n [] (BeyondDS.tup [encMat (q n) a,encVec (q n) v])).map fun z => z.2.headD false) =
      (AvgPHETH.uniformDist qc).bind fun fresh =>
        let y := (packPair (q n) (outputWidth n (q n))
          (liftMatrix (finMatrix a) (quotientMatrix (q n) (uniformWidth n (q n)) (quotientWidth n (q n))
            n (sampleCount n) fresh),v)).take (chosenWordWidth n (q n) (χ n))
        signExperiment F D n budget (PMF.pure y) := by
    rw [replay_activation Q S G D d B p q χ heQ heS n _ hOne]
    change (AvgPHETH.uniformDist (p.eval n)).map (C _) = _
    let frame := BeyondDS.tup [encMat (q n) a,encVec (q n) v]
    have hPadFn : (C frame) ∘ List.take (qc+sc) = C frame := funext (hPad frame)
    change (AvgPHETH.uniformDist (p.eval n)).map (C frame) = _
    rw [← hPadFn,← PMF.map_comp,PPSLattice.uniformDist_take (qc+sc) (p.eval n) (hp n)]
    rw [fair_append_map]
    apply GarbRows.bind_congr_support
    intro u hu
    have hu' : u.length=qc := GarbRows.uniform_length _ _ hu
    let y := (packPair (q n) (outputWidth n (q n))
      (liftMatrix (finMatrix a) (quotientMatrix (q n) (uniformWidth n (q n)) (quotientWidth n (q n))
        n (sampleCount n) u),v)).take (chosenWordWidth n (q n) (χ n))
    have hAct : (fun coins => C frame (u++coins)) =
        (fun coins => signMachine G D.run (mark,F.t n,budget,y,coins)) := by
      funext coins
      exact replayCore_exact G D.run clock u coins hClock a v hu'
    rw [hAct]
    exact signMachine_law F D G n budget y rfl (fun s hs => (heG n s (cube_of_length _ _ hs)).1)

  unfold lweDistProb
  congr 2
  simp_rw [hRun]
  rw [← signExperiment_bind, candidateLaw_eq]
  unfold liftedChallengeFinite
  simp only [PMF.map_bind,PMF.map_comp,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rfl

theorem ensemble_secure {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) (hLWE : LWEHard q χ) : IsPRG (ensemble q χ) (fun _ => 0) :=
  ensemble_secure_of_exact_replay hε h hLWE sampleCount_pt (exact_replay h)

end PPSLattice.LWEPRG

end

theorem solution {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : PPSLattice.LWERegime ε q χ) (hLWE : PPSLattice.LWEHard q χ) :
    ∃ G : HILL.PRG.FunEns, HILL.PRG.IsPRG G (fun _ => 0) :=
  ⟨PPSLattice.LWEPRG.ensemble q χ, PPSLattice.LWEPRG.ensemble_secure hε h hLWE⟩
