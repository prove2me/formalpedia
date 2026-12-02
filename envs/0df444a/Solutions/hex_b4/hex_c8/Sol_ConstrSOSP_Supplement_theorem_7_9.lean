-- Prove2me | solution 1 for ConstrSOSP.Supplement.theorem_7_9
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T17:39:26.01116+00:00
-- url     : https://prove2.me/submissions/72ff8c05-e3b2-4421-a3e6-5d3c3e62e44e

import Definitions.hex_33.hex_35.Def_ConstrSOSP_Supplement_InPLS
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_5f.hex_a2.Def_ConstrSOSP_Supplement_encInstGen
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_26.hex_72.Def_OAILP_QF_BitStackProcedures
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_ca.hex_86.Thm_CookPvsNP_stack_program_correct
import Definitions.hex_19.hex_5a.Def_OAILP_QF_BitStackUnary
import Theorems.hex_97.hex_e6.Thm_CookPvsNP_tm_compose_poly_witness
import Definitions.hex_72.hex_c8.Def_QAlgorithms_ClassicalRationalEncoding
import Theorems.hex_8b.hex_23.Thm_CookPvsNP_tm_output_length_le
import Theorems.hex_5d.hex_61.Thm_PPADSIS_SubexpSIS_Compile_uniform_circuits
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Definitions.hex_86.hex_7e.Def_ConstrSOSP_nodeOf
import Mathlib.Data.Nat.Size
import Definitions.hex_8e.hex_fe.Def_ConstrSOSP_RunOut
import Definitions.hex_e8.hex_5b.Def_ConstrSOSP_Supplement_Violation
import Definitions.hex_c9.hex_5b.Def_ConstrSOSP_IsSOSP2
import Definitions.hex_60.hex_58.Def_ConstrSOSP_Supplement_FixedDimSosp2
import Mathlib
import Theorems.hex_a4.hex_c3.Thm_OAI_Optimization_LinearProgramming_Compression_exists_small_rat_feasible
import Theorems.hex_9b.hex_55.Thm_InfoLossLAR_WorstCase_RegevSketch_native_integer_determinant
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_c6.hex_48.Def_ConstrSOSP_IsSOSP1
import Definitions.hex_7c.hex_1c.Def_HighDimProb_QuadraticForms_OperatorNorm
import Definitions.hex_88.hex_bf.Def_ConstrSOSP_Supplement_EvalsD
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Theorems.hex_f4.hex_d4.Thm_InfoLossLAR_WorstCase_RegevSketch_native_integer_psd_test
import Definitions.hex_f4.hex_bd.Def_ConstrSOSP_Supplement_GenProblem
import Definitions.hex_d1.hex_5b.Def_ConstrSOSP_Poly
import Theorems.hex_cb.hex_c8.Thm_NonsmoothLojasiewicz_Continuous_tarski_seidenberg_parametric

-- SuppPrefixCircuit
section
namespace ConstrSOSP.Supplement.PrefixCircuit
set_option autoImplicit false
abbrev Word := List Bool
abbrev CG := PPADSIS.SubexpSIS.Gate
abbrev CC := PPADSIS.SubexpSIS.Circuit

/-- The three initial gates supply a false and a true wire from the first real input. -/
def preload (n : ℕ) : List Gate := [.notG 0,.andG 0 n,.notG (n+1)]
def constWire (n : ℕ) (b : Bool) : ℕ := if b then n+2 else n+1

/-- Hardwire the prefix, preserve the free input wires and shift the original gates. -/
def wire (p : Word) (n i : ℕ) : ℕ :=
  if i < p.length then constWire n (p.getD i false)
  else if i < p.length+n then i-p.length else i-p.length+3

def transGate (p : Word) (n : ℕ) : CG → Gate
  | .const b => .orG (constWire n b) (constWire n b)
  | .not i => .notG (wire p n i)
  | .and i j => .andG (wire p n i) (wire p n j)
  | .or i j => .orG (wire p n i) (wire p n j)

def specialize (p : Word) (n : ℕ) (C : CC) : Circuit :=
  ⟨n,preload n ++ C.gates.map (transGate p n), C.outs.map (wire p n)⟩

def value (w : Word) : Gate → Bool
  | .andG i j => w.getD i false && w.getD j false
  | .orG i j => w.getD i false || w.getD j false
  | .notG i => !(w.getD i false)
def step (w : Word) (g : Gate) := w ++ [value w g]
def oldStep (w : Word) (g : CG) := w ++ [g.value w]

def boot (x : Word) : Word := [!(x.getD 0 false),false,true]
private theorem boot_run (x : Word) (n : ℕ) (hn : x.length=n) (hp : 0 < n) :
    (preload n).foldl step x = x ++ boot x := by
  subst n
  have first (as : Word) : (x++as).getD 0 false = x.getD 0 false := List.getD_append _ _ _ _ hp
  have at0 (as : Word) : (x++as).getD x.length false = as.getD 0 false := by
    rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
  have at1 (as : Word) : (x++as).getD (x.length+1) false = as.getD 1 false := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp
  simp only [preload,List.foldl_cons,List.foldl_nil,step,value,List.append_assoc,first,at0,at1,
    List.cons_append,List.nil_append,boot]
  cases h : x.getD 0 false <;> rfl

private theorem const_get (x tail : Word) (b : Bool) :
    (x ++ (boot x ++ tail)).getD (constWire x.length b) false = b := by
  rw [List.getD_append_right _ _ _ _ (by cases b <;> simp [constWire])]
  cases b <;> simp [constWire,boot,List.getD]

private theorem wire_get (p x tail : Word) (i : ℕ) :
    (x ++ (boot x ++ tail)).getD (wire p x.length i) false = (p ++ (x ++ tail)).getD i false := by
  unfold wire
  split
  · next h => rw [const_get,List.getD_append _ _ _ _ h]
  · next hp =>
    rw [List.getD_append_right p (x++tail) false i (by omega)]
    split
    · next h => rw [List.getD_append x (boot x++tail) false _ (by omega),List.getD_append x tail false _ (by omega)]
    · next h =>
      rw [List.getD_append_right x (boot x++tail) false _ (by omega),List.getD_append_right x tail false _ (by omega)]
      rw [List.getD_append_right _ _ _ _ (by simp [boot]; omega)]
      congr 1
      simp [boot]; omega

private theorem gate_correct (p x tail : Word) (g : CG) :
    value (x ++ (boot x ++ tail)) (transGate p x.length g) = g.value (p ++ (x ++ tail)) := by
  cases g <;> simp only [transGate,value,PPADSIS.SubexpSIS.Gate.value,const_get,wire_get,Bool.or_self]

private theorem run_correct (p x v : Word) (gs : List CG) :
    ∃ out : Word, (gs.map (transGate p x.length)).foldl step (x ++ (boot x ++ v)) = x ++ (boot x ++ out) ∧
      gs.foldl oldStep (p ++ (x ++ v)) = p ++ (x ++ out) := by
  induction gs generalizing v with
  | nil => exact ⟨v,rfl,rfl⟩
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons,step,oldStep,gate_correct,List.append_assoc]
    apply ih

theorem eval_specialize (p x : Word) (C : CC) (hx : 0 < x.length) :
    (specialize p x.length C).eval x = C.eval (p ++ x) := by
  obtain ⟨v,new,old⟩ := run_correct p x [] C.gates
  simp only [List.append_nil] at new old
  change ((specialize p x.length C).outs.map fun i => (((specialize p x.length C).gates.foldl step x).getD i false)) =
    C.outs.map (fun i => (C.gates.foldl oldStep (p ++ x)).getD i false)
  simp only [specialize,List.foldl_append,boot_run x _ rfl hx,new,old,List.map_map,Function.comp_def,wire_get]

private def legal (k : ℕ) : Gate → Prop
  | .andG i j => i<k ∧ j<k
  | .orG i j => i<k ∧ j<k
  | .notG i => i<k

private theorem wire_lt (p : Word) {n k i : ℕ} (hi : i < p.length+n+k) : wire p n i < n+3+k := by
  unfold wire constWire
  split_ifs <;> omega

private theorem trans_legal (p : Word) (n k : ℕ) (g : CG) (h : g.WF (p.length+n+k)) :
    legal (n+3+k) (transGate p n g) := by
  cases g with
  | const b => cases b <;> simp [transGate,legal,constWire] <;> omega
  | not i => exact wire_lt p h
  | and i j => exact ⟨wire_lt p h.1,wire_lt p h.2⟩
  | or i j => exact ⟨wire_lt p h.1,wire_lt p h.2⟩

theorem wf_specialize (p : Word) (n : ℕ) (C : CC) (hn : 0 < n) (hC : C.WF)
    (input : C.nIn = p.length+n) (output : C.outs.length=n) : (specialize p n C).WF := by
  refine ⟨?_,by simpa [specialize] using output,?_⟩
  · intro i hi
    change i < (preload n ++ C.gates.map (transGate p n)).length at hi
    change legal (n+i) ((preload n ++ C.gates.map (transGate p n))[i])
    by_cases h : i<3
    · interval_cases i <;> simp [preload,legal] <;> omega
    · have h3 : (preload n).length ≤ i := by simpa [preload] using Nat.le_of_not_lt h
      simp only [List.getElem_append_right h3,List.getElem_map]
      have q : i-3<C.gates.length := by simp [specialize,preload] at hi; omega
      have hg := hC.1 (i-3) q
      rw [input] at hg
      change legal (n+i) (transGate p n (C.gates[i-3]'q))
      rw [show n+i = n+3+(i-3) by omega]
      exact trans_legal p n (i-3) _ hg
  · intro o ho
    obtain ⟨j,hm,rfl⟩ := List.mem_map.mp ho
    have hj := hC.2.1 j hm
    rw [input] at hj
    simpa [specialize,preload,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using wire_lt p hj

end ConstrSOSP.Supplement.PrefixCircuit
end

-- SuppReadMany
section
namespace ConstrSOSP.Supplement.Many
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
abbrev Word := List Bool
variable {A X : Type} [Coding A] [Coding X]

theorem word_length (w : Word) : (enc w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (encodeList encodeBool (b::w)).length = _
    rw [EncodedList.cons_length]
    change 2*1+1+(enc w).length=_
    simp only [List.length_cons]
    omega

def advance (read : Word → A × Word) (ticks : List Unit) (s : Word) : Word :=
  ticks.foldl (fun w _ => (read w).2) s

@[fun_prop] theorem advanceP (read : Word → A × Word) (hr : OAI.MetricKMedian.Binary.Automatic.Poly read) (short : ∀ w, (read w).2.length ≤ w.length) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun x : List Unit × Word => advance read x.1 x.2) := by
  let step : OAI.MetricKMedian.Binary.Automatic.Poly (fun p : Word × Unit => (read p.1).2) := OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp hr OAI.MetricKMedian.Binary.Automatic.Poly.fst)
  refine ⟨step.program.listFoldLinear () 0 ?_⟩
  intro w _
  simp only [zero_mul,add_zero,word_length]
  exact Nat.mul_le_mul_left _ (short w)

@[fun_prop] theorem takeP {B : Type} [Coding B] [Inhabited B] {l : X → List B} {n : X → ℕ}
    (hl : OAI.MetricKMedian.Binary.Automatic.Poly l) (hn : OAI.MetricKMedian.Binary.Automatic.Poly n) : OAI.MetricKMedian.Binary.Automatic.Poly (fun x => (l x).take (n x)) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun q : List B × ℕ => q.1.take q.2) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program (PolyProgram.listTake enc default)) (OAI.MetricKMedian.Binary.Automatic.Poly.pair hl hn)

@[fun_prop] theorem dropP {B : Type} [Coding B] [Inhabited B] {l : X → List B} {n : X → ℕ}
    (hl : OAI.MetricKMedian.Binary.Automatic.Poly l) (hn : OAI.MetricKMedian.Binary.Automatic.Poly n) : OAI.MetricKMedian.Binary.Automatic.Poly (fun x => (l x).drop (n x)) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun q : List B × ℕ => q.1.drop q.2) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program (PolyProgram.listDrop enc default)) (OAI.MetricKMedian.Binary.Automatic.Poly.pair hl hn)

def readMany (read : Word → A × Word) (ticks : List Unit) (s : Word) : List A × Word :=
  ((List.range ticks.length).map (fun i => (read (advance read (ticks.take i) s)).1),advance read ticks s)

@[fun_prop] theorem readManyP [Inhabited A] (read : Word → A × Word) (hr : OAI.MetricKMedian.Binary.Automatic.Poly read) (short : ∀ w, (read w).2.length ≤ w.length) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun x : List Unit × Word => readMany read x.1 x.2) := by
  unfold readMany
  apply OAI.MetricKMedian.Binary.Automatic.Poly.pair _ (advanceP read hr short)
  apply OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (x : List Unit × Word) (i : ℕ) => (read (advance read (x.1.take i) x.2)).1) _ (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.fst)
  apply OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst
  apply OAI.MetricKMedian.Binary.Automatic.Poly.comp hr
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (advanceP read hr short) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (takeP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst OAI.MetricKMedian.Binary.Automatic.Poly.fst) OAI.MetricKMedian.Binary.Automatic.Poly.snd) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd OAI.MetricKMedian.Binary.Automatic.Poly.fst))

theorem advance_iter (read : Word → A × Word) (ticks : List Unit) (s : Word) :
    advance read ticks s = (fun w => (read w).2)^[ticks.length] s := by
  induction ticks generalizing s with
  | nil => rfl
  | cons t ts ih => exact (ih _).trans (Function.iterate_succ_apply _ _ _).symm

theorem readMany_short (read : Word → A × Word) (short : ∀ w, (read w).2.length ≤ w.length) (t : List Unit) (s : Word) :
    (readMany read t s).2.length ≤ s.length := by
  change (advance read t s).length ≤ s.length
  induction t generalizing s with
  | nil => rfl
  | cons a t ih => exact (ih _).trans (short _)

theorem readMany_enc (read : Word → A × Word) (put : A → Word)
    (roundTrip : ∀ a s, read (put a ++ s) = (a,s)) (xs : List A) (tail : Word) (ticks : List Unit)
    (hlen : ticks.length=xs.length) :
    readMany read ticks (xs.flatMap put ++ tail) = (xs,tail) := by
  have loc (ys : List A) (i : ℕ) (s : Word) (le : i ≤ ys.length) :
      (fun w => (read w).2)^[i] (ys.flatMap put ++ s) = (ys.drop i).flatMap put ++ s := by
    induction i generalizing ys with
    | zero => simp
    | succ i ih =>
      cases ys with
      | nil => simp at le
      | cons a ys =>
        simpa only [Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,roundTrip,
          List.drop_succ_cons] using ih ys (by simpa using le)
  unfold readMany
  apply Prod.ext
  · dsimp only
    apply List.ext_getElem
    · simp [readMany,hlen]
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      simp only [advance_iter,List.length_take,hlen,Nat.min_eq_left hj.le,loc xs i tail hj.le]
      rw [List.drop_eq_getElem_cons hj,List.flatMap_cons,List.append_assoc,roundTrip]
  · simp [readMany,advance_iter,hlen,loc]

end ConstrSOSP.Supplement.Many
end

-- SuppParamMany
section
namespace ConstrSOSP.Supplement.Many
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {A T : Type} [Coding A] [Coding T] [Inhabited A]
abbrev State (T : Type) := T × Word
def paramAdvance (read : T × Word → A × Word) (ticks : List Unit) (s : T × Word) :=
  ticks.foldl (fun w _ => (w.1,(read w).2)) s

@[fun_prop] theorem paramAdvanceP (read : T × Word → A × Word) (hr : OAI.MetricKMedian.Binary.Automatic.Poly read) (short : ∀ w, (read w).2.length ≤ w.2.length) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun x : List Unit × (T × Word) => paramAdvance read x.1 x.2) := by
  let step : OAI.MetricKMedian.Binary.Automatic.Poly (fun p : (T × Word) × Unit => (p.1.1,(read p.1).2)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst OAI.MetricKMedian.Binary.Automatic.Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp hr OAI.MetricKMedian.Binary.Automatic.Poly.fst))
  refine ⟨step.program.listFoldLinear () 0 ?_⟩
  intro w _
  simp only [zero_mul,add_zero]
  change (encodePair enc enc (w.1,(read w).2)).length ≤ (encodePair enc enc w).length
  rw [encodePair_length,encodePair_length,word_length,word_length]
  dsimp only
  have h := short w
  omega

theorem paramAdvance_eq (read : T × Word → A × Word) (p : T) (ticks : List Unit) (s : Word) :
    paramAdvance read ticks (p,s) = (p,advance (fun w => read (p,w)) ticks s) := by
  induction ticks generalizing s with
  | nil => rfl
  | cons a ts ih => exact ih _

@[fun_prop] theorem paramManyP (read : T × Word → A × Word) (hr : OAI.MetricKMedian.Binary.Automatic.Poly read)
    (short : ∀ w, (read w).2.length ≤ w.2.length) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun x : List Unit × (T × Word) => readMany (fun w => read (x.2.1,w)) x.1 x.2.2) := by
  have whole : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : List Unit × (T × Word) => (paramAdvance read x.1 x.2).2) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (paramAdvanceP read hr short)
  have item : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : (List Unit × (T × Word)) × ℕ => (read (paramAdvance read (x.1.1.take x.2) x.1.2)).1) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp hr (OAI.MetricKMedian.Binary.Automatic.Poly.comp (paramAdvanceP read hr short)
      (OAI.MetricKMedian.Binary.Automatic.Poly.pair (takeP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst OAI.MetricKMedian.Binary.Automatic.Poly.fst) OAI.MetricKMedian.Binary.Automatic.Poly.snd) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd OAI.MetricKMedian.Binary.Automatic.Poly.fst))))
  have items := OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (x : List Unit × (T × Word)) (i : ℕ) => (read (paramAdvance read (x.1.take i) x.2)).1)
    item (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.fst)
  refine ⟨(OAI.MetricKMedian.Binary.Automatic.Poly.pair items whole).program.congr _ ?_⟩
  rintro ⟨t,p,s⟩
  simp [readMany,paramAdvance_eq]

end ConstrSOSP.Supplement.Many
end

-- SuppNativeCodec
section
namespace ConstrSOSP.Supplement.NativeCodec
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.LocalHamiltonian
set_option autoImplicit false
abbrev Bits := List Bool

private theorem quote_eq (bs : Bits) : quote bs = bs.flatMap (fun b => [true,b]) ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [quote,ih]
theorem encBin_quote (n : ℕ) : encBin n = quote n.bits ++ [false] := by
  rw [quote_eq]; simp [encBin,List.append_assoc]

def split (rest : Bool) (w : Bits) := (WordTransducer.projecting rest).run none w
@[fun_prop] theorem splitP (rest : Bool) : OAI.MetricKMedian.Binary.Automatic.Poly (split rest) := by
  exact ⟨(BooleanLists.unpackProgram.comp (WordTransducer.projecting rest).program).comp BooleanLists.packProgram⟩
def natRead (w : Bits) : ℕ × Bits := (Word.value (split false w), (split true w).tail)
@[fun_prop] theorem natReadP : OAI.MetricKMedian.Binary.Automatic.Poly natRead :=
  OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=Word.value) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program BooleanLists.valueProgram) (splitP false))
    (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=List.tail) OAI.MetricKMedian.Binary.Automatic.Poly.list_tail (splitP true))
theorem natRead_enc (n : ℕ) (tail : Bits) : natRead (encBin n ++ tail) = (n,tail) := by
  simp only [natRead, split, encBin_quote, List.append_assoc, WordTransducer.projecting_pair,
    Bool.false_eq_true,if_false,if_true,Word.value_bits,List.singleton_append,List.tail_cons]

def intRead (w : Bits) : ℤ × Bits :=
  (Signed.value (w.head?.getD false) (natRead w.tail).1, (natRead w.tail).2)
@[fun_prop] theorem intReadP : OAI.MetricKMedian.Binary.Automatic.Poly intRead := by
  have n := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=natRead) natReadP (OAI.MetricKMedian.Binary.Automatic.Poly.list_tail (α:=Bool))
  apply OAI.MetricKMedian.Binary.Automatic.Poly.pair
  · apply OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Bool × ℕ => Signed.value p.1 p.2) (g:=fun w : Bits => (w.head?.getD false,(natRead w.tail).1)) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intFromParts)
    exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.list_head false) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst n)
  · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd n
theorem intRead_enc (z : ℤ) (tail : Bits) : intRead (encInt z ++ tail) = (z,tail) := by
  have hz := Signed.value_parts z
  by_cases hs : z < 0 <;> simp [intRead,encInt,natRead_enc,Signed.sign,hs] at hz ⊢ <;> exact hz

def ratRead (w : Bits) : ℚ × Bits :=
  let a := intRead w
  let b := natRead a.2
  (mkRat a.1 b.1,b.2)
@[fun_prop] theorem ratReadP : OAI.MetricKMedian.Binary.Automatic.Poly ratRead := by
  have a := OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd intReadP
  have b := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=natRead) natReadP a
  apply OAI.MetricKMedian.Binary.Automatic.Poly.pair
  · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℤ × ℕ => mkRat p.1 p.2) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.mkRational) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst intReadP) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst b))
  · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd b
theorem ratRead_enc (q : ℚ) (tail : Bits) : ratRead (encRat q ++ tail) = (q,tail) := by
  simp [ratRead, encRat,List.append_assoc,intRead_enc,natRead_enc]

@[fun_prop] theorem encBinP : OAI.MetricKMedian.Binary.Automatic.Poly encBin := by
  have e : OAI.MetricKMedian.Binary.Automatic.Poly (fun n : ℕ => quote n.bits) := ⟨(PolyProgram.quote.comp BooleanLists.packProgram).recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩
  let p := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : Bits × Bits => x.1 ++ x.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair e (Automatic.Poly.const [false]))
  exact ⟨p.program.congr _ (fun n => (encBin_quote n).symm)⟩

@[fun_prop] theorem encIntP : OAI.MetricKMedian.Binary.Automatic.Poly encInt := by
  have signP : OAI.MetricKMedian.Binary.Automatic.Poly Signed.sign := ⟨PolyProgram.intSign⟩
  have absP : OAI.MetricKMedian.Binary.Automatic.Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
  have p := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun v : Bool × Bits => v.1 :: v.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_cons (OAI.MetricKMedian.Binary.Automatic.Poly.pair signP (OAI.MetricKMedian.Binary.Automatic.Poly.comp encBinP absP))
  refine ⟨p.program.congr _ ?_⟩
  intro z
  by_cases h : z < 0 <;> simp [encInt,Signed.sign,h]

@[fun_prop] theorem encRatP : OAI.MetricKMedian.Binary.Automatic.Poly encRat := by
  unfold encRat
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : Bits × Bits => x.1 ++ x.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=encInt) encIntP (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.ratNum))
      (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=encBin) encBinP (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.ratDen)))
private theorem tailRun_le (w : Bits) (s : Option Bool) : ((WordTransducer.projecting true).run s w).length ≤ w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    cases s with
    | none =>
      change ((WordTransducer.projecting true).run (some (!b)) w).length ≤ w.length + 1
      exact (ih _).trans (Nat.le_succ _)
    | some c =>
      cases c with
      | false =>
        change ((WordTransducer.projecting true).run none w).length ≤ w.length+1
        exact (ih _).trans (Nat.le_succ _)
      | true => simpa only [WordTransducer.projecting_done,if_true] using (le_refl ((b::w).length))
theorem natRead_short (w : Bits) : (natRead w).2.length ≤ w.length := by
  have h := tailRun_le w none
  simp only [natRead,split,List.length_tail]
  omega
theorem intRead_short (w : Bits) : (intRead w).2.length ≤ w.length := by
  have h := natRead_short w.tail
  simp only [intRead,List.length_tail] at *
  omega
theorem ratRead_short (w : Bits) : (ratRead w).2.length ≤ w.length :=
  (natRead_short (intRead w).2).trans (intRead_short w)
end ConstrSOSP.Supplement.NativeCodec
end

-- GenWire
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching PacingComplexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open NativeCodec Many

abbrev Bytes := List Bool
abbrev Mat := List (List ℚ)
def ticks (s : Bytes) (n : ℕ) := (s.take n).map (fun _ => ())
@[fun_prop] theorem ticksP : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : Bytes × ℕ => ticks x.1 x.2) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (_ : Bytes × ℕ) (_ : Bool) => ()) (Automatic.Poly.const ()) (takeP OAI.MetricKMedian.Binary.Automatic.Poly.fst OAI.MetricKMedian.Binary.Automatic.Poly.snd)
theorem ticks_exact {s : Bytes} {n : ℕ} (h : n ≤ s.length) : (ticks s n).length=n := by simp [ticks,Nat.min_eq_left h]
def ratList (n : ℕ) (s : Bytes) := readMany ratRead (ticks s n) s
@[fun_prop] theorem ratListP : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : ℕ × Bytes => ratList x.1 x.2) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun z : List Unit × Bytes => readMany ratRead z.1 z.2) (g:=fun x : ℕ × Bytes => (ticks x.2 x.1,x.2)) (readManyP ratRead ratReadP ratRead_short) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp (g:=fun x : ℕ × Bytes => (x.2,x.1)) ticksP (OAI.MetricKMedian.Binary.Automatic.Poly.pair OAI.MetricKMedian.Binary.Automatic.Poly.snd OAI.MetricKMedian.Binary.Automatic.Poly.fst)) OAI.MetricKMedian.Binary.Automatic.Poly.snd)
theorem ratList_short (z : ℕ × Bytes) : (ratList z.1 z.2).2.length ≤ z.2.length := readMany_short _ ratRead_short _ _
theorem ratPositive (q : ℚ) : 1≤(encRat q).length := by
  unfold encRat encInt
  split <;> simp
theorem rats_long (qs : List ℚ) : qs.length ≤ (qs.flatMap encRat).length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have h := ratPositive q
    simp only [List.length_cons,List.flatMap_cons,List.length_append]; omega
theorem ratList_spec (qs : List ℚ) (s : Bytes) :
    ratList qs.length (qs.flatMap encRat ++ s) = (qs,s) := by
  have hl := rats_long qs
  exact readMany_enc _ encRat ratRead_enc _ _ _ (ticks_exact (by simp only [List.length_append]; omega))

def vector (s : Bytes) := let h := natRead s; ratList h.1 h.2
@[fun_prop] theorem vectorP : OAI.MetricKMedian.Binary.Automatic.Poly vector := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun z : ℕ × Bytes => ratList z.1 z.2) (g:=natRead) ratListP natReadP
theorem vector_spec {n : ℕ} (x : Fin n → ℚ) (s : Bytes) :
    vector (encRatVec n x ++ s) = (List.ofFn x,s) := by
  simp only [vector,encRatVec,List.append_assoc,natRead_enc]
  have h := ratList_spec (List.ofFn x) s
  simpa [List.ofFn_eq_map,List.flatMap_map,Function.comp_def] using h

def rows (m n : ℕ) (s : Bytes) := readMany (ratList n) (ticks s m) s
@[fun_prop] theorem rowsP : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : ℕ × ℕ × Bytes => rows x.1 x.2.1 x.2.2) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (g:=fun x : ℕ × ℕ × Bytes => (ticks x.2.2 x.1,x.2)) (paramManyP (fun x : ℕ × Bytes => ratList x.1 x.2) ratListP ratList_short)
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp (g:=fun x : ℕ × ℕ × Bytes => (x.2.2,x.1)) ticksP (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd OAI.MetricKMedian.Binary.Automatic.Poly.snd) OAI.MetricKMedian.Binary.Automatic.Poly.fst)) OAI.MetricKMedian.Binary.Automatic.Poly.snd)

def words (a : Mat) := a.flatMap (fun r => r.flatMap encRat)

theorem many_cons {T : Type} [Coding T] (rd : Bytes → T × Bytes) (u : Unit) (ts : List Unit) (s : Bytes) :
    readMany rd (u::ts) s =
      ((rd s).1::(readMany rd ts (rd s).2).1,(readMany rd ts (rd s).2).2) := by
  simp [readMany,List.range_succ_eq_map,advance,Function.comp_def]

theorem rows_spec (a : Mat) (n : ℕ) (s : Bytes) (width : ∀ r ∈ a, r.length=n)
    (le : a.length ≤ (words a ++ s).length) : rows a.length n (words a ++ s) = (a,s) := by
  have helper (ls : Mat) (allGood : ∀ r ∈ ls, r.length=n) (t : List Unit) (ht : t.length=ls.length) :
      readMany (ratList n) t (words ls ++ s) = (ls,s) := by
    induction ls generalizing t with
    | nil => have : t=[] := List.length_eq_zero_iff.mp ht; subst t; rfl
    | cons r rs ih =>
      cases t with
      | nil => simp at ht
      | cons u t =>
        have len : t.length=rs.length := by simpa using ht
        have ihrest := ih (fun y hy => allGood y (by simp [hy])) t len
        have rd : ratList n (words (r::rs) ++ s) = (r,words rs ++ s) := by
          rw [←allGood r (by simp)]
          simpa [words,List.append_assoc] using ratList_spec r (words rs ++ s)
        rw [many_cons,rd,ihrest]
  exact helper a width _ (ticks_exact le)

end ConstrSOSP.Supplement.GenWire
end

-- CircuitWireInput
section
namespace ConstrSOSP.Supplement.BinaryCircuit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Many NativeCodec GenWire PPADSIS.SubexpSIS
abbrev Word := List Bool
abbrev Token := Bool × Bool × Bool × ℕ × ℕ
def head (s : Word) := s.head?.getD false
@[fun_prop] theorem headP : OAI.MetricKMedian.Binary.Automatic.Poly head := OAI.MetricKMedian.Binary.Automatic.Poly.list_head false

def number (s : Word) := (Word.value (split false s), split true s)
@[fun_prop] theorem numberP : OAI.MetricKMedian.Binary.Automatic.Poly number :=
  OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=Word.value) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program BooleanLists.valueProgram) (splitP false)) (splitP true)
theorem number_ok (n : ℕ) (s : Word) : number (encNat n ++ s)=(n,s) := by
  have q (bits : Word) : bits.flatMap (fun b => [true,b]) ++ [false] = quote bits := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp [quote,ih]
  simp [number,encNat,q,split,WordTransducer.projecting_pair,Word.value_bits]
theorem number_short (s : Word) : (number s).2.length ≤ s.length := by
  change (split true s).length ≤ s.length

  induction s with
  | nil => rfl
  | cons b s ih =>
    clear ih
    have all (s : Word) (p : Option Bool) : ((WordTransducer.projecting true).run p s).length ≤ s.length := by
      induction s generalizing p with
      | nil => cases p <;> rfl
      | cons b s ih =>
        cases p with
        | none => exact (ih _).trans (Nat.le_succ _)
        | some p =>
          cases p
          · exact (ih _).trans (Nat.le_succ _)
          · simp [WordTransducer.projecting_done]
    exact all _ _
def token : PPADSIS.SubexpSIS.Gate → Token
  | .const b => (false,false,b,0,0)
  | .not i => (false,true,false,i,0)
  | .and i j => (true,false,false,i,j)
  | .or i j => (true,true,false,i,j)

def scan (s : Word) : Token × Word :=
  let a := head s
  let b := head s.tail
  let w := s.tail.tail
  let p := number w
  let q := number p.2
  if a then ((true,b,false,p.1,q.1),q.2)
  else if b then ((false,true,false,p.1,0),p.2)
  else ((false,false,head w,0,0),w.tail)

@[fun_prop] theorem scanP : OAI.MetricKMedian.Binary.Automatic.Poly scan := by
  unfold scan
  apply OAI.MetricKMedian.Binary.Automatic.Poly.ite
  · exact headP
  · apply OAI.MetricKMedian.Binary.Automatic.Poly.pair
    · apply OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const true)
      apply OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp headP OAI.MetricKMedian.Binary.Automatic.Poly.list_tail)
      apply OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const false)
      exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail)))
        (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail)))))
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail))))
  · apply OAI.MetricKMedian.Binary.Automatic.Poly.ite
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp headP OAI.MetricKMedian.Binary.Automatic.Poly.list_tail
    · apply OAI.MetricKMedian.Binary.Automatic.Poly.pair
      · exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const false) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const true)
          (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const false) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail))) (Automatic.Poly.const 0))))
      · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp numberP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail))
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const false) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const false)
        (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp headP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail)) (Automatic.Poly.const (0,0)))))
        (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_tail OAI.MetricKMedian.Binary.Automatic.Poly.list_tail))
theorem scan_ok (g : PPADSIS.SubexpSIS.Gate) (s : Word) : scan (g.enc ++ s)=(token g,s) := by
  cases g <;> simp [scan,PPADSIS.SubexpSIS.Gate.enc,head,token,List.append_assoc,number_ok]
theorem scan_short (s : Word) : (scan s).2.length ≤ s.length := by
  have hi := number_short s.tail.tail
  have hj := number_short (number s.tail.tail).2
  have hs : s.tail.tail.length ≤ s.length := by simp only [List.length_tail]; omega
  dsimp only [scan]
  split
  · exact hj.trans (hi.trans hs)
  · split
    · exact hi.trans hs
    · simp only [List.length_tail]; omega

end ConstrSOSP.Supplement.BinaryCircuit
end

-- CircuitWireDecode
section
namespace ConstrSOSP.Supplement.BinaryCircuit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS Many GenWire
set_option autoImplicit false

private theorem readMany_map {A B : Type} [Coding B] (read : Word → B × Word) (put : A → Word) (repr : A → B)
    (rt : ∀ a s, read (put a ++ s) = (repr a,s)) (xs : List A) (tail : Word) (ts : List Unit) (ht : ts.length=xs.length) :
    readMany read ts (xs.flatMap put ++ tail) = (xs.map repr,tail) := by
  induction xs generalizing ts with
  | nil =>
    have e : ts = [] := List.length_eq_zero_iff.mp ht
    subst ts; rfl
  | cons x xs ih =>
    cases ts with
    | nil => simp at ht
    | cons u ts =>
      have hl : ts.length=xs.length := by simpa using ht
      simp only [many_cons,List.flatMap_cons,List.append_assoc,rt,ih ts hl,List.map_cons]

def parseCircuit (w : Word) : List Token × List ℕ :=
  let h := number (number w).2
  let g := readMany scan (ticks h.2 h.1) h.2
  let o := number g.2
  (g.1,(readMany number (ticks o.2 o.1) o.2).1)
@[fun_prop] theorem parseCircuitP : Automatic.Poly parseCircuit := by
  have h := Automatic.Poly.comp (f:=number) numberP (Automatic.Poly.comp Automatic.Poly.snd numberP)
  have gbuf := Automatic.Poly.comp Automatic.Poly.snd h
  have gs := Automatic.Poly.comp (f:=fun p : List Unit × Word => readMany scan p.1 p.2) (readManyP scan scanP scan_short)
    (Automatic.Poly.pair (Automatic.Poly.comp (f:=fun p : Word × ℕ => ticks p.1 p.2) ticksP (Automatic.Poly.pair gbuf (Automatic.Poly.comp Automatic.Poly.fst h))) gbuf)
  have o := Automatic.Poly.comp (f:=number) numberP (Automatic.Poly.comp Automatic.Poly.snd gs)
  have obuf := Automatic.Poly.comp Automatic.Poly.snd o
  have os := Automatic.Poly.comp (f:=fun p : List Unit × Word => readMany number p.1 p.2) (readManyP number numberP number_short)
    (Automatic.Poly.pair (Automatic.Poly.comp (f:=fun p : Word × ℕ => ticks p.1 p.2) ticksP (Automatic.Poly.pair obuf (Automatic.Poly.comp Automatic.Poly.fst o))) obuf)
  exact Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst gs) (Automatic.Poly.comp Automatic.Poly.fst os)
private theorem length_codes {α : Type} (xs : List α) (put : α → Word) (h : ∀ a, 0 < (put a).length) :
    xs.length ≤ (xs.flatMap put).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := h a; omega
theorem parseCircuit_enc (c : PPADSIS.SubexpSIS.Circuit) : parseCircuit c.enc = (c.gates.map token,c.outs) := by
  let ou := c.outs.flatMap encNat
  let tail := encNat c.outs.length ++ ou
  let buf := c.gates.flatMap PPADSIS.SubexpSIS.Gate.enc ++ tail
  have hraw : c.enc = encNat c.nIn ++ (encNat c.gates.length ++ buf) := by simp [buf,tail,ou,PPADSIS.SubexpSIS.Circuit.enc,List.append_assoc]
  have gh : c.gates.length ≤ buf.length := by
    have q := length_codes c.gates PPADSIS.SubexpSIS.Gate.enc (by intro g; cases g <;> simp [PPADSIS.SubexpSIS.Gate.enc])
    simpa [buf] using (Nat.le_add_right _ tail.length).trans' q
  have oh : c.outs.length ≤ ou.length := length_codes c.outs encNat (by intro i; simp [encNat])
  have gd := readMany_map scan PPADSIS.SubexpSIS.Gate.enc token scan_ok c.gates tail (ticks buf c.gates.length) (by simp [ticks,Nat.min_eq_left gh])
  have od := readMany_enc number encNat number_ok c.outs [] (ticks ou c.outs.length) (by simp [ticks,Nat.min_eq_left oh])
  change readMany scan (ticks buf c.gates.length) buf = _ at gd
  simp only [List.append_nil] at od
  unfold parseCircuit
  rw [hraw,number_ok,number_ok]
  dsimp only
  rw [gd]
  change (c.gates.map token,(readMany number (ticks (number tail).2 (number tail).1) (number tail).2).1) = _
  rw [show number tail = (c.outs.length,ou) from number_ok _ _,od]
end ConstrSOSP.Supplement.BinaryCircuit
end

-- CookStack
section
namespace ConstrSOSP.CookStack
open OAI.ExactQuantumFactoring.BitStackProgram CookPvsNP

variable {K : Type} [DecidableEq K]

def keep : StackProg K Bool := .act (fun _ _ => .keep)
def push (k : K) (b : Bool) : StackProg K Bool := .act (fun _ j => if j=k then .push b else .keep)
def pop (k : K) : StackProg K Bool := .act (fun _ j => if j=k then .pop else .keep)
def nonempty (k : K) (top : K → Option Bool) := (top k).isSome
def bit (k : K) (top : K → Option Bool) := (top k).getD false

def consume (k : K) (f t : StackProg K Bool) : StackProg K Bool :=
  .branch (bit k) (.seq (pop k) t) (.seq (pop k) f)

def compile : Program K → StackProg K Bool
  | .skip => keep
  | .push k b => push k b
  | .seq p q => .seq (compile p) (compile q)
  | .cases k n f t => .branch (nonempty k) (consume k (compile f) (compile t)) (compile n)
  | .loop k f t => .loop (nonempty k) (consume k (compile f) (compile t))

theorem run_keep (s : Store K) : keep.Exec s s 1 := by
  exact StackProg.Exec.act _ _

theorem act_of (g : (K → Option Bool) → K → StackAct Bool) (s t : Store K)
    (h : StackProg.applyAct g s = t) : (StackProg.act g).Exec s t 1 := by
  cases h
  exact .act _ _

theorem run_push (s : Store K) (k : K) (b : Bool) :
    (push k b).Exec s (Function.update s k (b :: s k)) 1 := by
  apply act_of
  funext j
  by_cases e : j=k <;> simp [StackProg.applyAct, e, StackAct.apply, Function.update]

theorem run_pop (s : Store K) (k : K) :
    (pop k).Exec s (Function.update s k (s k).tail) 1 := by
  apply act_of
  funext j
  by_cases e : j=k <;> simp [StackProg.applyAct, e, StackAct.apply, Function.update]

private theorem consumed {s t : Store K} {k : K} {f tr : StackProg K Bool} {b : Bool}
    {xs : List Bool} {n : ℕ} (head : s k=b::xs)
    (hb : (if b then tr else f).Exec (Function.update s k xs) t n) :
    (consume k f tr).Exec s t (1+(1+1+n)) := by
  have hp : (pop k).Exec s (Function.update s k xs) 1 := by simpa [head] using run_pop s k
  cases b
  · apply StackProg.Exec.branchFalse (by simp [bit,head])
    exact .seq hp hb
  · apply StackProg.Exec.branchTrue (by simp [bit,head])
    exact .seq hp hb

theorem compile_runs {p : Program K} {s t : Store K} {n : ℕ} (hr : Runs p s t n) :
    ∃ m, m+1 ≤ 6*n ∧ (compile p).Exec s t m := by
  induction hr with
  | skip s => exact ⟨1,by decide,run_keep s⟩
  | push s a b => exact ⟨1,by decide,run_push s a b⟩
  | seq hp hq ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨u+1+v,by omega,.seq hp' hq'⟩
  | cases_nil head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+u,by omega,.branchFalse (by simp [nonempty,head]) h⟩
  | cases_false head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+(1+(1+1+u)),by omega,.branchTrue (by simp [nonempty,head]) (consumed head h)⟩
  | cases_true head _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    exact ⟨1+(1+(1+1+u)),by omega,.branchTrue (by simp [nonempty,head]) (consumed head h)⟩
  | loop_nil head => exact ⟨1,by decide,.loopFalse (by simp [nonempty,head])⟩
  | loop_false head _ _ ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨1+(1+(1+1+u))+1+v,by omega,.loopTrue (by simp [nonempty,head]) (consumed head hp') hq'⟩
  | loop_true head _ _ ip iq =>
    obtain ⟨u,hu,hp'⟩ := ip
    obtain ⟨v,hv,hq'⟩ := iq
    exact ⟨1+(1+(1+1+u))+1+v,by omega,.loopTrue (by simp [nonempty,head]) (consumed head hp') hq'⟩

theorem boundPoly (p : Polynomial ℕ) : ∃ A d : ℕ, ∀ n, p.eval n ≤ A*(n+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,i,ha⟩ := hp
    obtain ⟨b,j,hb⟩ := hq
    refine ⟨a+b,max i j,fun n => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact add_le_add ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
      ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
  | monomial m c =>
    exact ⟨c,m,fun n => by simp only [Polynomial.eval_monomial]; gcongr; omega⟩

theorem poly_of_total {f : List Bool → List Bool} (p : Procedure id id f) :
    PolyTimeComputable f := by
  obtain ⟨A,d,hb⟩ := boundPoly p.bound
  obtain ⟨k,hk⟩ := polynomial_absorb (6*A) d 0
  apply stack_program_polytime (compile p.program) p.input p.output f k
  intro w
  obtain ⟨c,hc,h⟩ := p.runs w
  obtain ⟨m,hm,he⟩ := compile_runs h
  refine ⟨singletonStore p.output (f w),m,?_,?_,by simp [singletonStore]⟩
  · have hcp : c ≤ A*(w.length+1)^d := hc.trans (hb w.length)
    have := Nat.mul_le_mul_left 6 hcp
    have ht := hk w.length
    rw [Nat.mul_assoc] at ht
    omega
  · convert he using 1 <;> first | rfl | (funext j; by_cases hj : j=p.input <;> simp [singletonStore, Function.update, hj])

end ConstrSOSP.CookStack
end

-- CookClock
section
namespace ConstrSOSP.CookClock
open CookPvsNP
open OAI.ExactQuantumFactoring.BitStackProgram

variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Register (K Q : Type) := K ⊕ (Q ⊕ Unit)

def fuel : Register K Q := .inr (.inr ())
def marker (q : Q) : Register K Q := .inr (.inl q)

def initial (ki : K) (xs : List Bool) (n : ℕ) : Register K Q → List Bool
  | .inl j => if j=ki then xs else []
  | .inr (.inl _) => []
  | .inr (.inr _) => List.replicate n true

def packed (c : StackCfg K Bool Q) (n : ℕ) : Register K Q → List Bool
  | .inl j => c.store j
  | .inr (.inl q) => if q=c.state then [true] else []
  | .inr (.inr _) => List.replicate n true

noncomputable def stateOf (M : StackMachine K Bool Q) (top : Register K Q → Option Bool) : Q :=
  open Classical in if h : ∃ q, top (marker q) = some true then Classical.choose h else M.initial

private theorem stateOf_packed (M : StackMachine K Bool Q) (c : StackCfg K Bool Q) (n : ℕ) :
    stateOf M (fun j => (packed c n j).head?) = c.state := by
  classical
  have h : ∃ q, ((packed c n (marker q)).head?) = some true :=
    ⟨c.state, by simp [packed,marker]⟩
  simp only [stateOf, dif_pos h]
  have recover (q : Q) (hq : (packed c n (marker q)).head? = some true) : q = c.state := by
    by_contra hn
    simp [packed,marker,hn] at hq
  exact recover _ (Classical.choose_spec h)

def splitInput : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false :: xs => (0,xs)
  | true :: xs => let (n,r) := splitInput xs; (n+1,r)

theorem split_encoded (n : ℕ) (xs : List Bool) :
    splitInput (List.replicate n true ++ false::xs) = (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,splitInput,ih]

theorem split_length (w : List Bool) : (splitInput w).1 ≤ w.length := by
  induction w with
  | nil => simp [splitInput]
  | cons b xs ih => cases b <;> simp [splitInput] <;> omega

def move (ki : K) : StackProg (Register K Q) Bool :=
  .act (fun _ j => if j=.inl ki then .pop else if j=fuel then .push true else .keep)

private theorem move_true (ki : K) (xs : List Bool) (n : ℕ) :
    (move (Q := Q) ki).Exec (initial ki (true::xs) n) (initial ki xs (n+1)) 1 := by
  apply CookStack.act_of
  funext j
  rcases j with j | q | u
  · by_cases h : j=ki <;> simp [StackProg.applyAct,initial,h,fuel,StackAct.apply]
  · simp [StackProg.applyAct,initial,fuel,StackAct.apply]
  · cases u; simp [StackProg.applyAct,initial,fuel,StackAct.apply,List.replicate_succ]

def scan (ki : K) : StackProg (Register K Q) Bool :=
  .loop (fun top => top (.inl ki) == some true) (move ki)

def afterTrue : List Bool → List Bool
  | true::xs => afterTrue xs
  | xs => xs

private theorem scan_exec (ki : K) (w : List Bool) (n : ℕ) :
    (scan (Q := Q) ki).Exec (initial ki w n)
      (initial ki (afterTrue w) (n+(splitInput w).1)) (3*(splitInput w).1+1) := by
  induction w generalizing n with
  | nil => exact .loopFalse (by simp [initial])
  | cons b w ih =>
    cases b
    · exact .loopFalse (by simp [initial])
    · have he := StackProg.Exec.loopTrue (test := fun top => top (.inl ki) == some true)
        (by simp [initial]) (move_true (Q := Q) ki w n) (ih (n+1))
      change (scan ki).Exec (initial ki (true::w) n)
        (initial ki (afterTrue w) (n+((splitInput w).1+1))) (3*((splitInput w).1+1)+1)
      rw [show n+((splitInput w).1+1) = (n+1)+(splitInput w).1 by omega,
        show 3*((splitInput w).1+1)+1 = 1+1+1+(3*(splitInput w).1+1) by omega]
      exact he

def beginSim (M : StackMachine K Bool Q) (ki : K) : StackProg (Register K Q) Bool :=
  .act (fun _ j => if j=.inl ki then .pop else if j=marker M.initial then .push true else .keep)

theorem after_tail (w : List Bool) : (afterTrue w).tail = (splitInput w).2 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [afterTrue,splitInput,ih]

private theorem begin_exec (M : StackMachine K Bool Q) (ki : K) (xs : List Bool) (n : ℕ) :
    (beginSim M ki).Exec (initial ki xs n)
      (packed (M.init ki xs.tail) n) 1 := by
  apply CookStack.act_of
  funext j
  rcases j with j | q | u
  · by_cases h : j=ki <;> simp [StackProg.applyAct,initial,packed,marker,h,StackAct.apply,StackMachine.init]
  · by_cases h : q=M.initial <;> simp [StackProg.applyAct,initial,packed,marker,h,StackAct.apply,StackMachine.init]
  · cases u; simp [StackProg.applyAct,initial,packed,marker,StackAct.apply,StackMachine.init]

noncomputable def tickAct (M : StackMachine K Bool Q) (top : Register K Q → Option Bool)
    (j : Register K Q) : StackAct Bool :=
  let q := stateOf M top
  let δ := M.next q (fun k => top (.inl k))
  match j with
  | .inl k => if M.done q then .keep else δ.2 k
  | .inr (.inl r) =>
    let next := if M.done q then q else δ.1
    if r=next then (if r=q then .keep else .push true) else .pop
  | .inr (.inr _) => .pop

private theorem tick_exec (M : StackMachine K Bool Q) (c : StackCfg K Bool Q) (n : ℕ) :
    (StackProg.act (tickAct M)).Exec (packed c (n+1)) (packed (M.step c) n) 1 := by
  apply CookStack.act_of
  funext j
  change (tickAct M (fun j => (packed c (n+1) j).head?) j).apply _ = _
  unfold tickAct
  rw [stateOf_packed]
  rcases j with j | r | u
  · by_cases h : M.done c.state <;> simp [StackMachine.step,packed,h,StackAct.apply]
  · let next := if M.done c.state then c.state else (M.next c.state (fun k => (c.store k).head?)).1
    have hn : (M.step c).state = next := by
      by_cases h : M.done c.state <;> simp [next,StackMachine.step,h]
    change (if r=next then (if r=c.state then StackAct.keep else .push true) else .pop).apply
      (if r=c.state then [true] else []) = (if r=(M.step c).state then [true] else [])
    rw [hn]
    split_ifs <;> rfl
  · cases u
    simp [packed, StackAct.apply, List.replicate_succ]

noncomputable def run (M : StackMachine K Bool Q) : StackProg (Register K Q) Bool :=
  .loop (fun top => (top fuel).isSome) (.act (tickAct M))

private theorem run_exec (M : StackMachine K Bool Q) (n : ℕ) (c : StackCfg K Bool Q) :
    (run M).Exec (packed c n) (packed (M.step^[n] c) 0) (3*n+1) := by
  induction n generalizing c with
  | zero => exact .loopFalse (by simp [fuel,packed])
  | succ n ih =>
    have hh := StackProg.Exec.loopTrue (test := fun top => (top fuel).isSome)
      (by simp [packed,fuel,List.replicate_succ]) (tick_exec M c n) (ih (M.step c))
    rw [Function.iterate_succ_apply, show 3*(n+1)+1 = 1+1+1+(3*n+1) by omega]
    exact hh

noncomputable def execute (M : StackMachine K Bool Q) (ki : K) :
    StackProg (Register K Q) Bool := .seq (scan ki) (.seq (beginSim M ki) (run M))

def timedValue (M : StackMachine K Bool Q) (ki ko : K) (w : List Bool) : List Bool :=
  let (n,x) := splitInput w
  (M.step^[n] (M.init ki x)).store ko

theorem timed_poly [Fintype K] [Fintype Q] (M : StackMachine K Bool Q) (ki ko : K) :
    PolyTimeComputable (timedValue M ki ko) := by
  classical
  obtain ⟨k,hk⟩ := polynomial_absorb 6 1 5
  apply stack_program_polytime (execute M ki) (.inl ki) (.inl ko) _ k
  intro w
  let n := (splitInput w).1
  let x := (splitInput w).2
  have h₁ := scan_exec (Q := Q) ki w 0
  have h₂ := begin_exec M ki (afterTrue w) n
  rw [after_tail] at h₂
  have h₃ := run_exec M n (M.init ki x)
  have hstart : initial (Q := Q) ki w 0 = fun j => if j=.inl ki then w else [] := by
    funext j
    rcases j with j | q | u <;> simp [initial]
  rw [hstart, Nat.zero_add] at h₁
  refine ⟨_,_,?_,StackProg.Exec.seq h₁ (.seq h₂ h₃),?_⟩
  · have hl := split_length w
    have := hk w.length
    simp only [pow_one] at this
    dsimp [n]
    omega
  · rfl

end ConstrSOSP.CookClock
end

-- CookProcedure
section
namespace ConstrSOSP.CookProcedure
open CookPvsNP OAI.ExactQuantumFactoring.BitStackProgram

abbrev Word := List Bool

private noncomputable def powClock : (d : ℕ) →
    Procedure (id : Word → Word) unaryCode (fun w => (w.length+1)^d)
  | 0 => (Procedure.constant id unaryCode 1).congrFun (by simp)
  | d+1 =>
    let base := Procedure.unarySuccessor.comp Procedure.length
    (Procedure.unaryMul.comp ((powClock d).pair base)).congrFun (by intro w; simp [pow_succ])

noncomputable def prep (A d : ℕ) : Procedure (id : Word → Word) id
    (fun w => List.replicate (A*(w.length+1)^d) true ++ false::w) :=
  let timed := Procedure.unaryMul.comp ((Procedure.constant id unaryCode A).pair (powClock d))
  let left : Procedure (id : Word → Word) id (fun w => List.replicate (A*(w.length+1)^d) true) :=
    timed.result (by intro w; rfl)
  let right : Procedure (id : Word → Word) id (fun w => false::w) :=
    (Procedure.prepend id [false]).result (by intro w; rfl)
  (Procedure.append.comp (left.pair right)).congrFun (by intro w; rfl)

private theorem compose {f g : Word → Word} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  obtain ⟨Γ₁,h₁,i₁,o₁,M₁,k₁,hr₁⟩ := hf
  obtain ⟨Γ₂,h₂,i₂,o₂,M₂,k₂,hr₂⟩ := hg
  letI := h₁
  letI := h₂
  exact tm_compose_poly_witness i₁ o₁ M₁ k₁ i₂ o₂ M₂ k₂ f g hr₁ hr₂

private theorem stopped_after {K Q : Type} (M : StackMachine K Bool Q)
    (s : StackCfg K Bool Q) (h : M.done s.state = true) (t : ℕ) :
    M.step^[t] s = s := by
  apply Function.iterate_fixed
  simp [StackMachine.step,h]

/-- Extend a partial-on-encodings procedure to a total Cook polynomial-time function.
The cutoff concerns only arbitrary malformed bit strings. -/
theorem extend {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β} (P : Procedure ea eb f) :
    ∃ F : Word → Word, PolyTimeComputable F ∧ ∀ a, F (ea a) = eb (f a) := by
  classical
  let prog := CookStack.compile P.program
  let M := prog.machine
  obtain ⟨A,d,hb⟩ := CookStack.boundPoly P.bound
  let time := fun w : Word => (6*A)*(w.length+1)^d
  let init := fun w : Word => List.replicate (time w) true ++ false::w
  let val := CookClock.timedValue M P.input P.output
  refine ⟨val ∘ init,
    compose (CookStack.poly_of_total (prep (6*A) d)) (CookClock.timed_poly M P.input P.output),?_⟩
  intro a
  obtain ⟨c,hc,h⟩ := P.runs a
  obtain ⟨m,hm,hh⟩ := CookStack.compile_runs h
  obtain ⟨l,hl,hr⟩ := stack_program_correct hh
  have hin : M.init P.input (ea a) = ⟨prog.entry,singletonStore P.input (ea a)⟩ := by
    unfold StackMachine.init
    congr 1
    funext j
    by_cases e : j=P.input <;> simp [StackMachine.init, singletonStore, Function.update, e]
  have htime : m ≤ time (ea a) := by
    have := Nat.mul_le_mul_left 6 (hc.trans (hb (ea a).length))
    dsimp [time]; rw [Nat.mul_assoc]; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le htime
  change CookClock.timedValue M P.input P.output (List.replicate (time (ea a)) true ++ false::ea a) = _
  unfold CookClock.timedValue
  rw [CookClock.split_encoded]
  change (M.step^[time (ea a)] (M.init P.input (ea a))).store P.output = _
  rw [ht, add_comm, Function.iterate_add_apply, hin, hr, stopped_after M ⟨l,singletonStore P.output (eb (f a))⟩ hl t]
  simp [singletonStore]

end ConstrSOSP.CookProcedure
end

-- SuppMachineBridge
section
namespace ConstrSOSP.Supplement.MetricRuntime
open OAI.MetricKMedian.Binary CookPvsNP Turing
open scoped Classical
noncomputable section
abbrev Instr (M : Machine) := TM2.Stmt (fun _ : M.K => Bool) M.Label M.State
abbrev Store (M : Machine) := M.K → List Bool
abbrev locations (M : Machine) := TM2.stmts M.code Finset.univ
abbrev PC (M : Machine) := (locations M : Type)
abbrev Control (M : Machine) := PC M × M.State

private theorem final_mem (M : Machine) : none ∈ locations M := by simp [locations,TM2.stmts]
private theorem start_mem (M : Machine) (l : M.Label) : some (M.code l) ∈ locations M := by
  simp only [locations,TM2.stmts,Finset.mem_insertNone,Finset.mem_biUnion,Option.mem_def,
    Option.some.injEq,Finset.mem_univ,true_and,forall_eq']
  exact ⟨l,TM2.stmts₁_self⟩

def cap (M : Machine) (p : Option (Instr M)) : PC M :=
  if h : p∈locations M then ⟨p,h⟩ else ⟨none,final_mem M⟩
@[simp] theorem cap_eq (M : Machine) (q : Option (Instr M)) (h : q∈locations M) : (cap M q).val=q := by
  simp [cap,h]

def allKeep (M : Machine) : M.K → StackAct Bool := fun _ => .keep
def setAt (M : Machine) (k : M.K) (act : StackAct Bool) : M.K → StackAct Bool :=
  fun i => if i=k then act else .keep

def action (M : Machine) (p : Option (Instr M)) (v : M.State) (t : M.K → Option Bool) :
    (Option (Instr M) × M.State) × (M.K → StackAct Bool) :=
  match p with
  | none | some .halt => ((none,v), allKeep M)
  | some (.goto f) => ((some (M.code (f v)),v),allKeep M)
  | some (.push k f q) => ((some q,v),setAt M k (.push (f v)))
  | some (.pop k f q) => ((some q,f v (t k)),setAt M k .pop)
  | some (.peek k f q) => ((some q,f v (t k)),allKeep M)
  | some (.load f q) => ((some q,f v),allKeep M)
  | some (.branch f a b) => ((some (if f v then a else b),v),allKeep M)

def sim (M : Machine) : StackMachine M.K Bool (Control M) where
  initial := (cap M (some (M.code M.main)),M.initial)
  done s := s.1.val.isNone
  next s t :=
    let r := action M s.1.val s.2 t
    ((cap M r.1.1,r.1.2),r.2)

def cfg (M : Machine) (p : Option (Instr M)) (v : M.State) (s : Store M) :
    StackCfg M.K Bool (Control M) := ⟨(cap M p,v),s⟩

def lift (M : Machine) (s : M.Cfg) := cfg M (s.l.map M.code) s.var s.stk

def depth (M : Machine) : Instr M → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => depth M q+1
  | .branch _ a b => max (depth M a) (depth M b)+1
  | .goto _ | .halt => 1

private theorem noChange (M : Machine) (s : Store M) :
    (fun j => (allKeep M j).apply (s j))=s := rfl
private theorem write_one (M : Machine) (s : Store M) (k : M.K) (act : StackAct Bool) :
    (fun j => (setAt M k act j).apply (s j)) = Function.update s k (act.apply (s k)) := by
  funext j
  by_cases h : j=k <;> simp [setAt,Function.update,h,StackAct.apply]

private theorem step_cfg (M : Machine) (q : Instr M) (h : some q ∈ locations M) (v : M.State) (s : Store M) :
    (sim M).step (cfg M (some q) v s) =
      let r := action M (some q) v (fun k => (s k).head?)
      cfg M r.1.1 r.1.2 (fun k => (r.2 k).apply (s k)) := by
  simp only [StackMachine.step,sim,cfg,cap_eq _ _ h,Option.isNone_some,Bool.false_eq_true,if_false]

private theorem followedBy {M : Machine} {a b c : StackCfg M.K Bool (Control M)} {D : ℕ}
    (h : (sim M).step a=b) (run : ∃ k ≤ D,(sim M).step^[k] b=c) :
    ∃ k ≤ D+1,(sim M).step^[k] a=c := by
  obtain ⟨k,hk,hc⟩ := run
  exact ⟨k+1,by omega,by rw [Function.iterate_succ_apply,h,hc]⟩

private theorem oneInstruction (M : Machine) (q : Instr M) (hq : some q ∈ locations M) (v : M.State) (s : Store M) :
    ∃ k ≤ depth M q, (sim M).step^[k] (cfg M (some q) v s) = lift M (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push i f q ih =>
    apply followedBy (step_cfg M _ hq v s)
    simp only [action,TM2.stepAux]
    rw [write_one]
    exact ih (TM2.stmts_trans (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq) _ _
  | pop i f q ih =>
    apply followedBy (step_cfg M _ hq v s)
    simp only [action,TM2.stepAux]
    rw [write_one]
    exact ih (TM2.stmts_trans (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq) _ _
  | peek i f q ih =>
    apply followedBy (step_cfg M _ hq v s)
    simp only [action,noChange,TM2.stepAux]
    exact ih (TM2.stmts_trans (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq) _ _
  | load f q ih =>
    apply followedBy (step_cfg M _ hq v s)
    simp only [action,noChange,TM2.stepAux]
    exact ih (TM2.stmts_trans (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq) _ _
  | branch f a b ia ib =>
    apply followedBy (step_cfg M _ hq v s)
    simp only [action,noChange,TM2.stepAux]
    cases hv : f v
    · obtain ⟨k,hk,h⟩ := ib (TM2.stmts_trans (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq) v s
      exact ⟨k,hk.trans (le_max_right _ _),h⟩
    · obtain ⟨k,hk,h⟩ := ia (TM2.stmts_trans (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq) v s
      exact ⟨k,hk.trans (le_max_left _ _),h⟩
  | goto f =>
    exact ⟨1,le_rfl,by simpa only [Function.iterate_one,action,noChange,lift,TM2.stepAux,Option.map_some] using step_cfg M (.goto f) hq v s⟩
  | halt =>
    exact ⟨1,le_rfl,by simpa only [Function.iterate_one,action,noChange,lift,TM2.stepAux,Option.map_none] using step_cfg M .halt hq v s⟩

def limit (M : Machine) := Finset.univ.sup fun l => depth M (M.code l)
theorem trace {M : Machine} {n : ℕ} {a b : M.Cfg} (h : Trace M.step n a b) :
    ∃ k ≤ n*limit M, (sim M).step^[k] (lift M a)=lift M b := by
  induction h with
  | refl a => exact ⟨0,by simp,rfl⟩
  | @cons n a b c hs rest ih =>
    obtain ⟨l,v,s⟩ := a
    cases l with
    | none => contradiction
    | some l =>
      have eq : TM2.stepAux (M.code l) v s = b := Option.some.inj hs
      obtain ⟨t,ht,hr⟩ := oneInstruction M (M.code l) (start_mem M l) v s
      obtain ⟨k,hk,hc⟩ := ih
      have hh : depth M (M.code l) ≤ limit M := Finset.le_sup (f:=fun t => depth M (M.code t)) (Finset.mem_univ l)
      refine ⟨k+t,by rw [Nat.succ_mul]; omega,?_⟩
      rw [Function.iterate_add_apply]
      change (sim M).step^[k] ((sim M).step^[t] (cfg M (some (M.code l)) v s)) = _
      rw [hr,eq,hc]

abbrev Word := List Bool

private theorem composed {f g : Word → Word} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  obtain ⟨_,f₁,i₁,o₁,M₁,k₁,hr₁⟩ := hf
  obtain ⟨_,f₂,i₂,o₂,M₂,k₂,hr₂⟩ := hg
  letI := f₁
  letI := f₂
  exact tm_compose_poly_witness i₁ o₁ M₁ k₁ i₂ o₂ M₂ k₂ f g hr₁ hr₂

/-- The finite Boolean-stack polynomial runtime gives a genuine total Cook transducer after clocking.
The bound and correctness on typed words suffice, since the clocked simulator also halts on all other words. -/
theorem cook_of_program {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (P : PolyProgram ea eb f) :
    ∃ F : Word → Word, PolyTimeComputable F ∧ ∀ a, F (ea a)=eb (f a) := by
  let M := P.machine
  obtain ⟨A₀,d,hb⟩ := CookStack.boundPoly P.time
  let a₀ := A₀*limit M
  let T := fun w : Word => a₀*(w.length+1)^d
  let addTime := fun w : Word => List.replicate (T w) true ++ false :: w
  let run := CookClock.timedValue (sim M) M.input M.output
  refine ⟨run ∘ addTime, composed (CookStack.poly_of_total (CookProcedure.prep a₀ d))
    (CookClock.timed_poly (sim M) M.input M.output),?_⟩
  intro x
  let out := eb (f x)
  let w := ea x
  have hrun : StateTransition.EvalsToInTime M.step (M.initialCfg w) (some (M.finalCfg out)) (P.time.eval w.length) := P.outputs x
  obtain ⟨k,ht,hs⟩ := trace (Trace.of_inTime hrun)
  have hk : k ≤ T w := by
    calc k ≤ hrun.steps*limit M := ht
         _ ≤ (A₀*(w.length+1)^d)*limit M := Nat.mul_le_mul_right _ (hrun.steps_le_m.trans (hb _))
         _ = T w := by dsimp [T,a₀]; ring
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hk
  change CookClock.timedValue (sim M) M.input M.output (List.replicate (T w) true ++ false :: w) = out
  unfold CookClock.timedValue
  rw [CookClock.split_encoded]
  change ((sim M).step^[T w] ((sim M).init M.input w)).store M.output=out
  have start : (sim M).init M.input w=lift M (M.initialCfg w) := rfl
  rw [he,add_comm k t,Function.iterate_add_apply,start,hs]
  have halt : (sim M).step (lift M (M.finalCfg out)) = lift M (M.finalCfg out) := by
    simp only [StackMachine.step,sim,lift,Machine.finalCfg,cfg,Option.map_none,cap_eq _ _ (final_mem M),
      Option.isNone_none,if_true]
  rw [Function.iterate_fixed halt]
  simp [lift,Machine.finalCfg,cfg]

end
end ConstrSOSP.Supplement.MetricRuntime
end

-- CookInput
section
namespace ConstrSOSP.CookInput
open QAlgorithms.LocalHamiltonian CardinalMatching

abbrev Word := List Bool
abbrev Parser (α : Type) := Word → Option (α × Word)

def natP : Parser ℕ
  | false :: false :: s => some (0, s)
  | true :: b :: s => (natP s).map fun (n, t) => (Nat.bit b n, t)
  | _ => none

@[simp] theorem natP_enc (n : ℕ) (s : Word) : natP (encBin n ++ s) = some (n, s) := by
  induction n using Nat.binaryRec' with
  | zero => simp [encBin, Nat.zero_bits, natP]
  | bit b n h ih =>
    simp [encBin, Nat.bits_append_bit _ _ h, natP, List.append_assoc] at ih ⊢
    rw [ih]
    exact ⟨n,rfl,rfl⟩

def intP : Parser ℤ
  | b :: s => (natP s).map fun (n,t) => (if b then -(n : ℤ) else (n : ℤ), t)
  | [] => none

@[simp] theorem intP_enc (z : ℤ) (s : Word) : intP (encInt z ++ s) = some (z,s) := by
  cases z with
  | ofNat n =>
    simp [encInt, intP, List.append_assoc, show ¬ (n : ℤ) < 0 by omega]
  | negSucc n =>
    simp [encInt, intP, List.append_assoc]
    omega

def ratP (s : Word) : Option (ℚ × Word) := do
  let (n,s) ← intP s
  let (d,s) ← natP s
  if d = 0 then none else some (Rat.divInt n d, s)

@[simp] theorem ratP_enc (q : ℚ) (s : Word) : ratP (encRat q ++ s) = some (q,s) := by
  simp [encRat, ratP, List.append_assoc, q.den_ne_zero, Rat.num_divInt_den]

def gateP : Parser Gate
  | false :: tag :: s => do
    let (i,s) ← natP s
    let (j,s) ← natP s
    return (if tag then Gate.orG i j else Gate.andG i j, s)
  | true :: false :: s => (natP s).map fun (i,t) => (.notG i, t)
  | _ => none

@[simp] theorem gateP_enc (g : Gate) (s : Word) : gateP (encGate g ++ s) = some (g,s) := by
  cases g <;> simp [encGate, gateP, List.append_assoc]

def manyP {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0, s => some ([],s)
  | k+1, s => do
    let (a,s) ← p s
    let (as,s) ← manyP p k s
    return (a::as,s)

theorem manyP_enc {α : Type} (p : Parser α) (enc : α → Word)
    (round : ∀ a s, p (enc a ++ s) = some (a,s)) (as : List α) (s : Word) :
    manyP p as.length (as.flatMap enc ++ s) = some (as,s) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [manyP, List.append_assoc, round, ih]

def countedP {α : Type} (p : Parser α) (s : Word) : Option (List α × Word) := do
  let (k,s) ← natP s
  if k ≤ s.length then manyP p k s else none

private theorem length_flatMap_ge {α : Type} (enc : α → Word) (hne : ∀ a, 0 < (enc a).length)
    (as : List α) : as.length ≤ (as.flatMap enc).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := hne a
    omega

theorem countedP_enc {α : Type} (p : Parser α) (enc : α → Word)
    (round : ∀ a s, p (enc a ++ s) = some (a,s)) (hne : ∀ a, 0 < (enc a).length)
    (as : List α) (s : Word) :
    countedP p (encBin as.length ++ as.flatMap enc ++ s) = some (as,s) := by
  have len : as.length ≤ (as.flatMap enc ++ s).length := by
    simp only [List.length_append]
    have := length_flatMap_ge enc hne as
    omega
  simpa [countedP, List.append_assoc, manyP_enc p enc round] using len

theorem positive_nat_code (n : ℕ) : 0 < (encBin n).length := by simp [encBin]
theorem positive_gate_code (g : Gate) : 0 < (encGate g).length := by
  cases g <;> simp [encGate]

def circuitP (s : Word) : Option (Circuit × Word) := do
  let (n,s) ← natP s
  let (g,s) ← countedP gateP s
  let (o,s) ← countedP natP s
  return (⟨n,g,o⟩,s)

@[simp] theorem circuitP_enc (C : Circuit) (s : Word) :
    circuitP (encCircuit C ++ s) = some (C,s) := by
  have hgs (t : Word) := countedP_enc gateP encGate gateP_enc positive_gate_code C.gates t
  have hos := countedP_enc natP encBin natP_enc positive_nat_code C.outs s
  simp only [List.append_assoc] at hgs hos
  simp [circuitP, encCircuit, List.append_assoc, hgs, hos]

def inputP (s : Word) : Option (Circuit × ℚ × ℚ) := do
  let (c,s) ← circuitP s
  let (x,s) ← ratP s
  let (y,s) ← ratP s
  if s.isEmpty && c.n == c.outs.length then return (c,x,y) else none

theorem inputP_enc (C : Circuit) (hw : C.WF) (x y : ℚ) :
    inputP (encCircuit C ++ encRat x ++ encRat y) = some (C,x,y) := by
  have endY := ratP_enc y []
  simp only [List.append_nil] at endY
  simp [inputP, List.append_assoc, endY, hw.2.1]

theorem encoding_injective {C D : Circuit} (hC : C.WF) (hD : D.WF) {x y u v : ℚ}
    (he : encCircuit C ++ encRat x ++ encRat y = encCircuit D ++ encRat u ++ encRat v) :
    C = D ∧ x = u ∧ y = v := by
  have hh := congrArg inputP he
  rw [inputP_enc _ hC, inputP_enc _ hD] at hh
  simpa using hh

def liftEvaluator {α : Type} (eval : Circuit → ℚ → ℚ → α) (write : α → Word) (s : Word) : Word :=
  match inputP s with
  | some (C,x,y) => write (eval C x y)
  | none => []

theorem liftEvaluator_enc {α : Type} (eval : Circuit → ℚ → ℚ → α) (write : α → Word)
    (C : Circuit) (hw : C.WF) (x y : ℚ) :
    liftEvaluator eval write (encCircuit C ++ encRat x ++ encRat y) = write (eval C x y) := by
  unfold liftEvaluator
  rw [inputP_enc _ hw]

end ConstrSOSP.CookInput
end

-- SuppLocalDescent
section
namespace ConstrSOSP.Supplement.LocalDescent
open QAlgorithms.LocalHamiltonian
abbrev Word := List Bool
abbrev PairWord := List (Option (Bool ⊕ Bool))
def tag (s t : Word) : PairWord := s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)

theorem circuitPair_unique {p g p' g' : Circuit}
    (h : encCircuit p ++ encCircuit g = encCircuit p' ++ encCircuit g') : p = p' ∧ g = g' := by
  have a := congrArg CookInput.circuitP h
  simp only [CookInput.circuitP_enc,Option.some.injEq,Prod.mk.injEq] at a
  refine ⟨a.1,?_⟩
  have b := congrArg (fun s : Word => CookInput.circuitP (s ++ [])) a.2
  simpa only [CookInput.circuitP_enc,Option.some.injEq,Prod.mk.injEq,and_true] using b

theorem answer_of_encoded_iff {p g : Circuit} (hp : p.WF) (hg : g.WF) (hn : p.n=g.n) (t : Word) :
    LocalOpt.answer (encCircuit p ++ encCircuit g) t ↔
      t.length=p.n ∧ p.app (nodeOf t) ≤ p.app (g.app (nodeOf t)) := by
  constructor
  · rintro ⟨q,r,_,_,_,h,ht,he⟩
    obtain ⟨rfl,rfl⟩ := circuitPair_unique h
    exact ⟨ht,he⟩
  · rintro ⟨ht,he⟩
    exact ⟨p,g,hp,hg,hn,rfl,ht,he⟩

/-- A finite-state descent construction, allowing its potential to be taken in any linear order.
Encoding widths, invalid state words and raw input strings are part of the certificate. -/
theorem reduces_of_descent {P : TetrisHard.Rows.SearchProblem} {S R : Type} [LinearOrder R]
    (encode : Word → Word) (decode : PairWord → Word) (circuit neighbor : Word → Circuit)
    (readState : Word → Word → S) (next : Word → S → S) (cost : Word → S → R)
    (he : CookPvsNP.PolyTimeComputable encode) (hd : CookPvsNP.PolyTimeComputable decode)
    (specified : ∀ s, P.valid s →
      encode s = encCircuit (circuit s) ++ encCircuit (neighbor s) ∧
      (circuit s).WF ∧ (neighbor s).WF ∧ (circuit s).n = (neighbor s).n)
    (porders : ∀ s, P.valid s → ∀ t, t.length = (circuit s).n →
      (circuit s).app (nodeOf t) ≤ (circuit s).app ((neighbor s).app (nodeOf t)) →
      cost s (readState s t) ≤ cost s (next s (readState s t)))
    (descends : ∀ s, P.valid s → ∀ t, t.length = (circuit s).n →
      ¬ P.answer s (decode (tag s t)) →
      cost s (next s (readState s t)) < cost s (readState s t)) :
    CardinalMatching.SearchReduces P LocalOpt := by
  refine ⟨encode,decode,he,hd,?_⟩
  intro s ok
  obtain ⟨hh,hp,hg,hn⟩ := specified s ok
  refine ⟨⟨circuit s,neighbor s,hp,hg,hn,hh⟩,?_⟩
  intro t ht
  rw [hh,answer_of_encoded_iff hp hg hn] at ht
  by_contra bad
  exact (not_lt_of_ge (porders s ok t ht.1 ht.2)) (descends s ok t ht.1 bad)

theorem poly_output_bound {A B : Type} {f : List A → List B} (h : CookPvsNP.PolyTimeComputable f) :
    ∃ k : ℕ, ∀ x, (f x).length ≤ x.length^k+k+x.length+1 := by
  obtain ⟨Γ,_,i,o,M,k,hr⟩ := h
  refine ⟨k,fun x => ?_⟩
  have ht := CookPvsNP.tm_output_length_le M (x.length^k+k) (x.map i)
  rw [(hr x).2] at ht
  simpa only [List.length_map] using ht

private theorem outs_le_len (p : Circuit) (hw : p.WF) : p.n ≤ (encCircuit p).length := by
  have h (xs : List ℕ) : xs.length ≤ (xs.flatMap encBin).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have := CookInput.positive_nat_code x
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have := h p.outs
  have := hw.2.1
  simp only [encCircuit,List.length_append]
  omega

theorem local_answers_short {s t : Word} (h : LocalOpt.answer s t) : t.length ≤ s.length := by
  obtain ⟨p,g,hp,_,_,rfl,he,_⟩ := h
  have := outs_le_len p hp
  simp only [List.length_append]
  omega

def timeSize (k n : ℕ) := n^k + k + n + 1

theorem bounded_answer {P : TetrisHard.Rows.SearchProblem} (h : CardinalMatching.SearchReduces P LocalOpt)
    (htotal : ∀ s, LocalOpt.valid s → ∃ t, LocalOpt.answer s t) :
    ∃ a b : ℕ, ∀ s, P.valid s → ∃ t, P.answer s t ∧
      t.length ≤ timeSize b (s.length+1+timeSize a s.length) := by
  obtain ⟨f,g,hf,hg,hc⟩ := h
  obtain ⟨a,ha⟩ := poly_output_bound hf
  obtain ⟨b,hb⟩ := poly_output_bound hg
  refine ⟨a,b,?_⟩
  intro s hs
  obtain ⟨ok,good⟩ := hc s hs
  obtain ⟨t,has⟩ := htotal _ ok
  refine ⟨_,good t has,?_⟩
  have lt := (local_answers_short has).trans (ha s)
  have lw : (tag s t).length ≤ s.length+1+timeSize a s.length := by
    simp only [tag,List.length_append,List.length_cons,List.length_map,timeSize]
    omega
  exact (hb (tag s t)).trans (by change _ ≤ (s.length+1+timeSize a s.length)^b+b+(s.length+1+timeSize a s.length)+1; gcongr)

end ConstrSOSP.Supplement.LocalDescent
end

-- TagInput
section
namespace ConstrSOSP.TagInput
open CookPvsNP

private def bags {A : Type} (k : Bool) (s t : List A) : Bool → List A := fun j => if j=k then s else t

private def act {A : Type} (k : Bool) (f : A → A) (h : Bool → Option A) (j : Bool) : StackAct A :=
  if j=k then .pop else match h k with | some a => .push (f a) | none => .keep

private def shift {A : Type} (k : Bool) (f : A → A) : StackProg Bool A :=
  .loop (fun h => (h k).isSome) (.act (act k f))

private theorem shift_run {A : Type} (k : Bool) (f : A → A) (s t : List A) :
    (shift k f).Exec (bags k s t) (bags k [] ((s.map f).reverse ++ t)) (3*s.length+1) := by
  induction s generalizing t with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    apply StackProg.Exec.loopFalse
    simp [bags]
  | cons a s ih =>
    have step : (StackProg.act (act k f)).Exec
        (bags k (a::s) t) (bags k s (f a::t)) 1 := by
      convert StackProg.Exec.act _ (bags k (a::s) t) using 1
      funext j
      by_cases h : j=k <;> simp [act,StackProg.applyAct,bags,h,StackAct.apply]
    have tailRun := ih (f a::t)
    have hrun := StackProg.Exec.loopTrue (test:=fun h : Bool → Option A => (h k).isSome)
      (by simp [bags]) step tailRun
    change (shift k f).Exec _ _ _ at hrun
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_add,Nat.mul_one] using (show (shift k f).Exec _ _ (3*(s.length+1)+1) by convert hrun using 1 <;> omega)

private theorem map_poly_same {A : Type} [Fintype A] [DecidableEq A] (f : A → A) :
    PolyTimeComputable (List.map f) := by
  obtain ⟨k,hk⟩ := polynomial_absorb 6 1 3
  apply stack_program_polytime (.seq (shift false f) (shift true id)) false false _ k
  intro w
  let out := w.map f
  have p := shift_run false f w []
  have q := shift_run true (id : A→A) out.reverse []
  have h1 : bags false [] out.reverse = bags true out.reverse [] := by funext j; cases j <;> rfl
  simp only [List.append_nil] at p
  rw [h1] at p
  simp only [List.map_id_fun,id_eq,List.reverse_reverse,List.append_nil,List.length_reverse] at q
  have comb := StackProg.Exec.seq p q
  refine ⟨bags true [] out,3*w.length+1+1+(3*out.length+1),?_,comb,by rfl⟩
  · have h := hk w.length
    simp only [pow_one] at h
    dsimp [out]; rw [List.length_map]; omega


abbrev Sym := Option (Bool ⊕ Bool)
def bit : Sym → Bool
  | some (.inl b) => b
  | some (.inr b) => b
  | none => false
def embed : Bool ↪ Sym := ⟨some ∘ Sum.inl,by intro a b h; simpa using h⟩

theorem poly : PolyTimeComputable (List.map bit) := by
  obtain ⟨Γ,fi,i,o,M,k,H⟩ := map_poly_same (embed ∘ bit)
  exact ⟨Γ,fi,i,embed.trans o,M,k,fun w => by
    simpa only [List.map_map,Function.comp_def,Function.Embedding.trans_apply] using H w⟩

theorem paired (s t : List Bool) :
    (s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)).map bit = s ++ false::t := by
  simp [List.map_map,Function.comp_def,bit]
end ConstrSOSP.TagInput
end

-- SuppTaggedVerifier
section
namespace ConstrSOSP.Supplement.TaggedVerifier
open CookPvsNP OAI.MetricKMedian.Binary
set_option autoImplicit false

private def bags {A : Type} (k : Bool) (s t : List A) : Bool → List A := fun j => if j=k then s else t

private def act {A : Type} (k : Bool) (f : A → A) (h : Bool → Option A) (j : Bool) : StackAct A :=
  if j=k then .pop else match h k with | some a => .push (f a) | none => .keep

private def shift {A : Type} (k : Bool) (f : A → A) : StackProg Bool A :=
  .loop (fun h => (h k).isSome) (.act (act k f))

private theorem shift_run {A : Type} (k : Bool) (f : A → A) (s t : List A) :
    (shift k f).Exec (bags k s t) (bags k [] ((s.map f).reverse ++ t)) (3*s.length+1) := by
  induction s generalizing t with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    apply StackProg.Exec.loopFalse
    simp [bags]
  | cons a s ih =>
    have step : (StackProg.act (act k f)).Exec
        (bags k (a::s) t) (bags k s (f a::t)) 1 := by
      convert StackProg.Exec.act _ (bags k (a::s) t) using 1
      funext j
      by_cases h : j=k <;> simp [act,StackProg.applyAct,bags,h,StackAct.apply]
    have tailRun := ih (f a::t)
    have hrun := StackProg.Exec.loopTrue (test:=fun h : Bool → Option A => (h k).isSome)
      (by simp [bags]) step tailRun
    change (shift k f).Exec _ _ _ at hrun
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_add,Nat.mul_one] using (show (shift k f).Exec _ _ (3*(s.length+1)+1) by convert hrun using 1 <;> omega)


private def emit {A : Type} (pre : A → Option A) (last : A → A) (a : A) :=
  (pre a).toList ++ [last a]

private def early {A : Type} (pre : A → Option A) (h : Bool → Option A) (j : Bool) : StackAct A :=
  if j then match h false >>= pre with | none => .keep | some a => .push a else .keep

private def spew {A : Type} (pre : A → Option A) (last : A → A) : StackProg Bool A :=
  .loop (fun h => (h false).isSome) (.seq (.act (early pre)) (.act (act false last)))

private theorem spew_run {A : Type} (pre : A → Option A) (last : A → A) (s t : List A) :
    (spew pre last).Exec (bags false s t) (bags false [] ((s.flatMap (emit pre last)).reverse ++ t)) (5*s.length+1) := by
  induction s generalizing t with
  | nil =>
    simp only [List.flatMap_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    apply StackProg.Exec.loopFalse
    simp [bags]
  | cons a s ih =>
    let extra := (pre a).toList ++ t
    have earlyStep : (StackProg.act (early pre)).Exec (bags false (a::s) t) (bags false (a::s) extra) 1 := by
      convert StackProg.Exec.act _ (bags false (a::s) t) using 1
      funext j
      cases j <;> cases h : pre a <;> simp [bags,StackProg.applyAct,early,extra,h,StackAct.apply]
    have lateStep : (StackProg.act (act false last)).Exec (bags false (a::s) extra) (bags false s (last a::extra)) 1 := by
      convert StackProg.Exec.act _ (bags false (a::s) extra) using 1
      funext j; cases j <;> simp [bags,StackProg.applyAct,act,StackAct.apply]
    have loop := StackProg.Exec.loopTrue (test:=fun h : Bool → Option A => (h false).isSome)
      (by simp [bags]) (.seq earlyStep lateStep) (ih (last a::extra))
    change (spew pre last).Exec _ _ _ at loop
    convert loop using 1
    · cases hh : pre a <;> simp [emit,List.reverse_append,List.append_assoc,extra,hh]
    · simp [List.length_cons]; omega

private theorem emit_poly {A : Type} [Fintype A] [DecidableEq A] (pre : A → Option A) (last : A → A) :
    PolyTimeComputable (fun s => s.flatMap (emit pre last)) := by
  obtain ⟨k,hk⟩ := polynomial_absorb 11 1 3
  apply stack_program_polytime (.seq (spew pre last) (shift true id)) false false _ k
  intro w
  let z := w.flatMap (emit pre last)
  have p := spew_run pre last w []
  have q := shift_run true (id : A→A) z.reverse []
  have same : bags false [] z.reverse = bags true z.reverse [] := by funext j; cases j <;> rfl
  simp only [List.append_nil] at p
  rw [same] at p
  simp only [List.map_id_fun,id_eq,List.reverse_reverse,List.append_nil,List.length_reverse] at q
  refine ⟨_,_,?_,StackProg.Exec.seq p q,by rfl⟩
  have len (u : List A) : (u.flatMap (emit pre last)).length ≤ 2*u.length := by
    induction u with
    | nil => simp
    | cons a u ih =>
      have l : (emit pre last a).length ≤ 2 := by cases h : pre a <;> simp [emit,h]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have h := hk w.length
  simp only [pow_one] at h
  have hl : z.length ≤ 2*w.length := len w
  omega

abbrev Sym := Option (Bool ⊕ Bool)
abbrev Word := List Bool
def extra : Sym → Option Sym
  | some (.inl _) => some (TagInput.embed true)
  | _ => none
def last (a : Sym) := TagInput.embed (TagInput.bit a)
def code : Sym → Word
  | some (.inl b) => [true,b]
  | some (.inr b) => [b]
  | none => [false]

theorem tagged_poly : PolyTimeComputable (fun w => w.flatMap code) := by
  obtain ⟨Γ,hΓ,i,o,M,k,H⟩ := emit_poly extra last
  refine ⟨Γ,hΓ,i,TagInput.embed.trans o,M,k,?_⟩
  intro w
  refine ⟨(H w).1,?_⟩
  rw [(H w).2]
  simp only [List.map_flatMap]
  congr 1
  funext s
  cases s with
  | none => rfl
  | some v => cases v <;> rfl

theorem tagged_pair (s t : Word) :
    (LocalDescent.tag s t).flatMap code = encodePair id id (s,t) := by
  have input (u : Word) : (u.map (some ∘ Sum.inl)).flatMap code ++ [false] = quote u := by
    induction u with
    | nil => rfl
    | cons b u ih => simpa only [List.map_cons,List.flatMap_cons,List.append_assoc,Function.comp_apply,
      code,List.cons_append,List.nil_append,quote] using congrArg (fun z => true::b::z) ih
  have output (u : Word) : (u.map (some ∘ Sum.inr)).flatMap code = u := by
    induction u with
    | nil => rfl
    | cons b u ih => simp [code,ih]
  simp only [LocalDescent.tag,List.flatMap_append,List.flatMap_cons,code,output,encodePair,id_eq]
  rw [← List.append_assoc,input]

open Automatic
theorem realizes_pair {Y : Type} [Coding Y] (f : Word × Word → Y) (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) :
    ∃ V : List Sym → Word, PolyTimeComputable V ∧ ∀ s t, V (LocalDescent.tag s t) = enc (f (s,t)) := by
  let s := (PolyProgram.fst (id : Word → Word) (id : Word → Word)).comp BooleanLists.packProgram
  let t := (PolyProgram.snd (id : Word → Word) (id : Word → Word)).comp BooleanLists.packProgram
  let V := (s.fanout t).comp hf.program
  obtain ⟨F,hF,out⟩ := MetricRuntime.cook_of_program V
  obtain ⟨Γ₁,h₁,i₁,o₁,M₁,k₁,run₁⟩ := tagged_poly
  obtain ⟨Γ₂,h₂,i₂,o₂,M₂,k₂,run₂⟩ := hF
  letI := h₁
  letI := h₂
  refine ⟨F ∘ (fun w => w.flatMap code),tm_compose_poly_witness i₁ o₁ M₁ k₁ i₂ o₂ M₂ k₂ _ _ run₁ run₂,?_⟩
  intro u v
  change F ((LocalDescent.tag u v).flatMap code)=_
  rw [tagged_pair,out (u,v)]
  rfl

theorem checker {R : Word → Word → Prop} (pred : Word × Word → Bool) (hp : OAI.MetricKMedian.Binary.Automatic.Poly pred)
    (hr : ∀ s t, pred (s,t) = true ↔ R s t) :
    ∃ V : List Sym → Word, PolyTimeComputable V ∧ ∀ s t, V (LocalDescent.tag s t) = [true] ↔ R s t := by
  obtain ⟨V,hV,ok⟩ := realizes_pair pred hp
  refine ⟨V,hV,fun s t => ?_⟩
  rw [ok]
  change [pred (s,t)]=[true] ↔ _
  simpa only [List.cons.injEq,and_true] using hr s t

end ConstrSOSP.Supplement.TaggedVerifier
end

-- SuppPotential
section
namespace ConstrSOSP.Supplement.LocalDescent

/-- Distinct bounded-denominator rationals are separated at the inverse square scale. -/
theorem rational_separation {a b : ℚ} (h : a < b) (D : ℕ) (ha : a.den ≤ D) (hb : b.den ≤ D) :
    1 ≤ (b-a) * (D : ℚ)^2 := by
  have pa : 0 < (a.den:ℚ) := by exact_mod_cast a.den_pos
  have pb : 0 < (b.den:ℚ) := by exact_mod_cast b.den_pos
  have ea : a * a.den = (a.num : ℚ) := (eq_div_iff pa.ne').mp (Rat.num_div_den a).symm
  have eb : b * b.den = (b.num : ℚ) := (eq_div_iff pb.ne').mp (Rat.num_div_den b).symm
  have hcomp : (a.num:ℚ)*b.den < (b.num:ℚ)*a.den := by
    rw [←ea,←eb]
    nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h pa) pb]
  have icomp : a.num*(b.den:ℤ) < b.num*(a.den:ℤ) := by exact_mod_cast hcomp
  have istep : 1 ≤ b.num*(a.den:ℤ)-a.num*(b.den:ℤ) := by omega
  have step : (1:ℚ) ≤ (b.num:ℚ)*a.den-(a.num:ℚ)*b.den := by exact_mod_cast istep
  calc
    1 ≤ (b.num:ℚ)*a.den-(a.num:ℚ)*b.den := step
    _ = (b-a)*(a.den*b.den) := by rw [←ea,←eb]; ring
    _ ≤ (b-a)*(D:ℚ)^2 := by
      rw [sq]
      gcongr <;> exact_mod_cast (by first | exact ha | exact hb)

def potentialRank (D : ℕ) (q : ℚ) : ℤ := ⌊q*(D:ℚ)^2⌋
theorem potentialRank_strict {a b : ℚ} (h : a < b) {D : ℕ} (ha : a.den ≤ D) (hb : b.den ≤ D) :
    potentialRank D a < potentialRank D b := by
  have hstep := rational_separation h D ha hb
  have hl : a*(D:ℚ)^2+1 ≤ b*(D:ℚ)^2 := by linarith
  have hh := Int.floor_mono hl
  rw [Int.floor_add_one] at hh
  exact hh

theorem potentialRank_le_iff {a b : ℚ} {D : ℕ} (ha : a.den ≤ D) (hb : b.den ≤ D) :
    potentialRank D a ≤ potentialRank D b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (potentialRank_strict hn hb ha)
  · intro h
    exact Int.floor_mono (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- A single bias preserves the exact rational score order and gives nonnegative circuit outputs. -/
theorem biased_potential_order {a b : ℚ} {D : ℕ} {bias : ℤ}
    (ha : a.den ≤ D) (hb : b.den ≤ D) (hla : -bias ≤ potentialRank D a)
    (hlb : -bias ≤ potentialRank D b) :
    (bias+potentialRank D a).toNat ≤ (bias+potentialRank D b).toNat ↔ a ≤ b := by
  rw [← potentialRank_le_iff ha hb]
  omega
end ConstrSOSP.Supplement.LocalDescent
end

-- SuppWordPotential
section
namespace ConstrSOSP.Supplement.WordPotential
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
abbrev Word := List Bool
variable {A : Type} [Coding A]
def power (ts : List Unit) : ℕ := Word.value (ts.map (fun _ => false) ++ [true])
@[fun_prop] theorem powerP : OAI.MetricKMedian.Binary.Automatic.Poly power := by
  apply OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=Word.value) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program BooleanLists.valueProgram)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Word × Word => p.1 ++ p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (_ : List Unit) (_ : Unit) => false) (Automatic.Poly.const false) OAI.MetricKMedian.Binary.Automatic.Poly.identity) (Automatic.Poly.const [true]))
private theorem zero_value (ts : List Unit) : Word.value (ts.map fun _ => false) = 0 := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [List.map_cons,Word.value_cons,ih]; rfl
theorem power_eq (ts : List Unit) : power ts = 2^ts.length := by
  rw [power,Word.value_append,zero_value,List.length_map]
  simp [Word.value_cons,Word.value_nil]

def padded (ts : List Unit) (v : ℕ) : Word :=
  v.bits.take ts.length ++ (ts.drop v.bits.length).map (fun _ => false)
@[fun_prop] theorem paddedP {ts : A → List Unit} {v : A → ℕ} (ht : OAI.MetricKMedian.Binary.Automatic.Poly ts) (hv : OAI.MetricKMedian.Binary.Automatic.Poly v) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => padded (ts a) (v a)) := by
  have bits : OAI.MetricKMedian.Binary.Automatic.Poly Nat.bits := ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩
  have bs := OAI.MetricKMedian.Binary.Automatic.Poly.comp bits hv
  have front := Many.takeP bs (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_length ht)
  have rest := Many.dropP ht (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_length bs)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Word × Word => p.1 ++ p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair front
    (OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (_ : A) (_ : Unit) => false) (Automatic.Poly.const false) rest))
theorem padded_length (ts : List Unit) (v : ℕ) : (padded ts v).length = ts.length := by
  simp only [padded,List.length_append,List.length_take,List.length_map,List.length_drop]; omega
private theorem node_value (w : Word) : nodeOf w = 1 + Word.value w := by
  have h : w.foldr (fun b n => (if b then 1 else 0) + 2*n) 0 = Word.value w := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a <;> simp [Word.value_cons,ih]
  exact congrArg (1+·) h
theorem padded_value (ts : List Unit) (v : ℕ) (hv : v < 2^ts.length) :
    nodeOf (padded ts v) = 1+v := by
  have len : v.bits.length ≤ ts.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hv
  simp only [padded,node_value,Word.value_append,List.take_of_length_le len,Word.value_bits,zero_value,Nat.mul_zero,Nat.add_zero]

def score (d : ℕ) (q : ℚ) : ℚ := (q+d)*d*d
def rank (d : ℕ) (q : ℚ) : ℕ := (score d q).num.natAbs / (score d q).den
@[fun_prop] theorem rankP {d : A → ℕ} {q : A → ℚ} (hd : OAI.MetricKMedian.Binary.Automatic.Poly d) (hq : OAI.MetricKMedian.Binary.Automatic.Poly q) : OAI.MetricKMedian.Binary.Automatic.Poly (fun a => rank (d a) (q a)) := by
  have r := OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.rat_ofNat hd
  have s := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1+p.2) OAI.MetricKMedian.Binary.Automatic.Poly.rat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair hq r)
  have prod := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1*p.2) OAI.MetricKMedian.Binary.Automatic.Poly.rat_mul (OAI.MetricKMedian.Binary.Automatic.Poly.pair s r)
  have square := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1*p.2) OAI.MetricKMedian.Binary.Automatic.Poly.rat_mul (OAI.MetricKMedian.Binary.Automatic.Poly.pair prod r)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.natDiv) (OAI.MetricKMedian.Binary.Automatic.Poly.pair
    (OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intAbs) (OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.ratNum) square))
    (OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.ratDen) square))
theorem rank_floor (d : ℕ) (q : ℚ) (h : -(d:ℚ) ≤ q) : (rank d q : ℤ) = ⌊score d q⌋ := by
  have hs : 0 ≤ score d q := by
    have hh : 0 ≤ q+(d:ℚ) := by linarith
    exact mul_nonneg (mul_nonneg hh (Nat.cast_nonneg d)) (Nat.cast_nonneg d)
  rw [rank,Int.natCast_ediv,Rat.floor_def',Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hs)]
theorem rank_order {d : ℕ} {a b : ℚ} (ha : a.den ≤ d) (hb : b.den ≤ d) (hla : -(d:ℚ) ≤ a) (hlb : -(d:ℚ) ≤ b) :
    rank d a ≤ rank d b ↔ a ≤ b := by
  rw [← Int.ofNat_le,rank_floor _ _ hla,rank_floor _ _ hlb]
  have shift (q : ℚ) : ⌊score d q⌋ = LocalDescent.potentialRank d q + (d:ℤ)^3 := by
    have e : score d q = q*(d:ℚ)^2 + (((d:ℤ)^3 : ℤ):ℚ) := by simp [score]; ring
    rw [e,Int.floor_add_intCast]; rfl
  rw [shift,shift,add_le_add_iff_right,LocalDescent.potentialRank_le_iff ha hb]

def width (ts : List Unit) := ts ++ ts ++ ts ++ [(),()]
@[fun_prop] theorem widthP : OAI.MetricKMedian.Binary.Automatic.Poly width := by
  let add {f g : List Unit → List Unit} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : List Unit × List Unit => p.1++p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair hf hg)
  exact add (add (add OAI.MetricKMedian.Binary.Automatic.Poly.identity OAI.MetricKMedian.Binary.Automatic.Poly.identity) OAI.MetricKMedian.Binary.Automatic.Poly.identity) (Automatic.Poly.const [(),()])
def encode (ts : List Unit) (q : ℚ) := padded (width ts) (rank (power ts) q)
@[fun_prop] theorem encodeP {ts : A → List Unit} {q : A → ℚ} (ht : OAI.MetricKMedian.Binary.Automatic.Poly ts) (hq : OAI.MetricKMedian.Binary.Automatic.Poly q) : OAI.MetricKMedian.Binary.Automatic.Poly (fun a => encode (ts a) (q a)) :=
  paddedP (OAI.MetricKMedian.Binary.Automatic.Poly.comp widthP ht) (rankP (OAI.MetricKMedian.Binary.Automatic.Poly.comp powerP ht) hq)
theorem rank_fits (ts : List Unit) (q : ℚ) (hl : -(power ts:ℚ) ≤ q) (hu : q ≤ (power ts:ℚ)) :
    rank (power ts) q < 2^(width ts).length := by
  let d := power ts
  have le : score d q ≤ 2*(d:ℚ)^3 := by
    calc score d q ≤ ((d:ℚ)+d)*d*d := by unfold score; gcongr
         _ = _ := by ring
  have h : (rank d q : ℤ) ≤ 2*(d:ℤ)^3 := by
    rw [rank_floor _ _ hl,Int.floor_le_iff]
    push_cast
    linarith
  have h' : rank d q ≤ 2*d^3 := by exact_mod_cast h
  have hp : 0 < d := by dsimp [d]; rw [power_eq]; positivity
  have wide : 2^(width ts).length = 4*d^3 := by
    simp only [width,List.length_append,List.length_cons,List.length_nil,zero_add,pow_add]
    rw [←power_eq]
    change d*d*d*4 = 4*d^3
    ring
  rw [wide]
  nlinarith [show 0 < d^3 by positivity]
theorem encode_order (ts : List Unit) (a b : ℚ) (ha : a.den ≤ power ts) (hb : b.den ≤ power ts)
    (hla : -(power ts:ℚ) ≤ a) (hua : a ≤ (power ts:ℚ)) (hlb : -(power ts:ℚ) ≤ b) (hub : b ≤ (power ts:ℚ)) :
    nodeOf (encode ts a) ≤ nodeOf (encode ts b) ↔ a ≤ b := by
  simp only [encode,padded_value _ _ (rank_fits ts a hla hua),padded_value _ _ (rank_fits ts b hlb hub),
    Nat.add_le_add_iff_left,rank_order ha hb hla hlb]

open QAlgorithms.LocalHamiltonian
theorem rational_bounds (ts : List Unit) (q : ℚ) (h : (encRat q).length ≤ ts.length) :
    q.den ≤ power ts ∧ -(power ts : ℚ) ≤ q ∧ q ≤ (power ts : ℚ) := by
  have part (n : ℕ) : n.bits.length ≤ (encBin n).length := by
    have wide (w : List Bool) : w.length ≤ (w.flatMap (fun b => [true,b])).length := by
      induction w with
      | nil => simp
      | cons b w ih => simp only [List.length_cons,List.flatMap_cons,List.length_append,List.length_nil]; omega
    simp only [encBin,List.length_append]; exact (wide _).trans (Nat.le_add_right _ _)
  have num := part q.num.natAbs
  have den := part q.den
  simp only [encRat,encInt,List.length_append] at h
  have ub (n : ℕ) (hb : n.bits.length ≤ ts.length) : n ≤ power ts := by
    rw [Nat.size_eq_bits_len] at hb
    rw [power_eq]; exact (Nat.size_le.mp hb).le
  have hn := ub q.num.natAbs (by omega)
  have hd := ub q.den (by omega)
  have hn' : |(q.num : ℚ)| ≤ (power ts : ℚ) := by exact_mod_cast (show |q.num| ≤ (power ts:ℤ) by simpa using (Int.ofNat_le.mpr hn))
  have d : 1 ≤ (q.den:ℚ) := by exact_mod_cast q.den_pos
  have p : 0 ≤ (power ts : ℚ) := by positivity
  have eq : q * (q.den:ℚ) = q.num := (eq_div_iff (by positivity)).mp (Rat.num_div_den q).symm
  have ha := abs_le.mp hn'
  refine ⟨hd,?_,?_⟩
  · by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ -q by linarith)]
  · by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ q by linarith)]

theorem padded_order (budget target : List Unit) (a b : ℚ) (ht : (width budget).length ≤ target.length)
    (ha : (encRat a).length ≤ budget.length) (hb : (encRat b).length ≤ budget.length) :
    nodeOf (padded target (rank (power budget) a)) ≤ nodeOf (padded target (rank (power budget) b)) ↔ a ≤ b := by
  obtain ⟨ad,al,au⟩ := rational_bounds budget a ha
  obtain ⟨bd,bl,bu⟩ := rational_bounds budget b hb
  have powers : 2^(width budget).length ≤ 2^target.length := Nat.pow_le_pow_right (by decide) ht
  rw [padded_value _ _ ((rank_fits _ _ al au).trans_le powers),
    padded_value _ _ ((rank_fits _ _ bl bu).trans_le powers),Nat.add_le_add_iff_left,rank_order ad bd al bl]
end ConstrSOSP.Supplement.WordPotential
end

-- CircuitFullDev
section
namespace ConstrSOSP.Supplement.BinaryCircuit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Many NativeCodec GenWire PrefixCircuit QAlgorithms.LocalHamiltonian
abbrev WireInput := Word × ℕ × ℕ
abbrev GateInput := Word × ℕ × Token

def wireCode (p : Word) (n i : ℕ) := encBin (wire p n i)
theorem wireP : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : WireInput => wire x.1 x.2.1 x.2.2) := by
  let size := OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_length (OAI.MetricKMedian.Binary.Automatic.Poly.fst (α:=Word) (β:=ℕ×ℕ))
  let n := OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.fst (α:=ℕ) (β:=ℕ)) (OAI.MetricKMedian.Binary.Automatic.Poly.snd (α:=Word))
  let i := OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.snd (α:=ℕ) (β:=ℕ)) (OAI.MetricKMedian.Binary.Automatic.Poly.snd (α:=Word))
  unfold wire constWire
  apply OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop (OAI.MetricKMedian.Binary.Automatic.Poly.nat_lt_comp i size)
  · apply OAI.MetricKMedian.Binary.Automatic.Poly.ite
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.list_getD_comp false OAI.MetricKMedian.Binary.Automatic.Poly.fst i
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ×ℕ => p.1+p.2) OAI.MetricKMedian.Binary.Automatic.Poly.nat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair n (Automatic.Poly.const 2))
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ×ℕ => p.1+p.2) OAI.MetricKMedian.Binary.Automatic.Poly.nat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair n (Automatic.Poly.const 1))
  · have diff := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ×ℕ => p.1-p.2) OAI.MetricKMedian.Binary.Automatic.Poly.nat_sub (OAI.MetricKMedian.Binary.Automatic.Poly.pair i size)
    apply OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop (OAI.MetricKMedian.Binary.Automatic.Poly.nat_lt_comp i (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ×ℕ => p.1+p.2) OAI.MetricKMedian.Binary.Automatic.Poly.nat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair size n))) diff
    exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ×ℕ => p.1+p.2) OAI.MetricKMedian.Binary.Automatic.Poly.nat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair diff (Automatic.Poly.const 3))

def gateOutput (p : Word) (n : ℕ) (g : Token) :=
  let i := wireCode p n g.2.2.2.1
  let j := wireCode p n g.2.2.2.2
  let c := encBin (constWire n g.2.2.1)
  if g.1 then [false,g.2.1] ++ i ++ j
  else if g.2.1 then [true,false] ++ i
  else [false,true] ++ c ++ c

theorem gateOutput_spec (p : Word) (n : ℕ) (g : PPADSIS.SubexpSIS.Gate) :
    gateOutput p n (token g)=encGate (transGate p n g) := by cases g <;> rfl

def packCompiled (p : Word) (n : ℕ) (gs : List Token) (outs : List ℕ) : Word :=
  let init := (preload n).flatMap encGate
  encBin n ++ encBin (3+gs.length) ++ init ++ (gs.flatMap (gateOutput p n)) ++
    encBin outs.length ++ outs.flatMap (wireCode p n)

theorem pack_spec (p : Word) (n : ℕ) (C : PPADSIS.SubexpSIS.Circuit) :
    packCompiled p n (C.gates.map token) C.outs = encCircuit (specialize p n C) := by
  simp [packCompiled,specialize,encCircuit,List.flatMap_map,gateOutput_spec,preload,List.append_assoc]
  rw [show 3+C.gates.length = C.gates.length+1+1+1 by omega]
  rw [show wireCode p n = (fun a => encBin (wire p n a)) from rfl]

variable {A : Type} [Coding A]
private theorem cat {u v : A → Word} (hu : Automatic.Poly u) (hv : Automatic.Poly v) :
    Automatic.Poly (fun a => u a ++ v a) := Automatic.Poly.comp (f:=fun p : Word × Word => p.1++p.2) Automatic.Poly.list_append (Automatic.Poly.pair hu hv)
private theorem add {u v : A → ℕ} (hu : Automatic.Poly u) (hv : Automatic.Poly v) :
    Automatic.Poly (fun a => u a + v a) := Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1+p.2) Automatic.Poly.nat_add (Automatic.Poly.pair hu hv)
private theorem cons {u : A → Bool} {v : A → Word} (hu : Automatic.Poly u) (hv : Automatic.Poly v) :
    Automatic.Poly (fun a => u a :: v a) := Automatic.Poly.comp (f:=fun p : Bool × Word => p.1 :: p.2) Automatic.Poly.list_cons (Automatic.Poly.pair hu hv)

@[fun_prop] theorem wireCodeP {p : A → Word} {n i : A → ℕ} (hp : Automatic.Poly p) (hn : Automatic.Poly n) (hi : Automatic.Poly i) :
    Automatic.Poly (fun a => wireCode (p a) (n a) (i a)) :=
  Automatic.Poly.comp (f:=encBin) encBinP (Automatic.Poly.comp (f:=fun v : WireInput => wire v.1 v.2.1 v.2.2) wireP (Automatic.Poly.pair hp (Automatic.Poly.pair hn hi)))

@[fun_prop] theorem gateOutputP {p : A → Word} {n : A → ℕ} {g : A → Token}
    (hp : Automatic.Poly p) (hn : Automatic.Poly n) (hg : Automatic.Poly g) :
    Automatic.Poly (fun a => gateOutput (p a) (n a) (g a)) := by
  have l := wireCodeP hp hn (Automatic.Poly.comp (f:=fun t : Token => t.2.2.2.1) (by fun_prop) hg)
  have r := wireCodeP hp hn (Automatic.Poly.comp (f:=fun t : Token => t.2.2.2.2) (by fun_prop) hg)
  have k : Automatic.Poly (fun a => constWire (n a) (g a).2.2.1) :=
    Automatic.Poly.ite (Automatic.Poly.comp (f:=fun t : Token => t.2.2.1) (by fun_prop) hg) (add hn (Automatic.Poly.const 2)) (add hn (Automatic.Poly.const 1))
  have c := Automatic.Poly.comp (f:=encBin) encBinP k
  have tag := Automatic.Poly.comp (f:=fun t : Token => t.2.1) (by fun_prop) hg
  have v := cons (Automatic.Poly.const false) (cons tag (Automatic.Poly.const []))
  unfold gateOutput
  apply Automatic.Poly.ite (Automatic.Poly.comp (f:=fun t : Token => t.1) Automatic.Poly.fst hg)
  · simpa only [List.append_assoc] using cat v (cat l r)
  · apply Automatic.Poly.ite tag
    · exact cat (Automatic.Poly.const [true,false]) l
    · simpa only [List.append_assoc] using cat (Automatic.Poly.const [false,true]) (cat c c)

private theorem preloadP {n : A → ℕ} (hn : Automatic.Poly n) : Automatic.Poly (fun a => (preload (n a)).flatMap encGate) := by
  have hN := Automatic.Poly.comp (f:=encBin) encBinP hn
  have next := Automatic.Poly.comp (f:=encBin) encBinP (add hn (Automatic.Poly.const 1))
  have raw := cat (Automatic.Poly.const ([true,false]++encBin 0++[false,false]++encBin 0)) (cat hN (cat (Automatic.Poly.const [true,false]) next))
  simpa only [preload,encGate,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using raw
@[fun_prop] theorem packCompiledP {p : A → Word} {n : A → ℕ} {gs : A → List Token} {os : A → List ℕ}
    (hp : Automatic.Poly p) (hn : Automatic.Poly n) (hg : Automatic.Poly gs) (ho : Automatic.Poly os) :
    Automatic.Poly (fun a => packCompiled (p a) (n a) (gs a) (os a)) := by
  have ng := Automatic.Poly.comp (f:=encBin) encBinP (add (Automatic.Poly.const 3) (Automatic.Poly.comp Automatic.Poly.list_length hg))
  have no := Automatic.Poly.comp (f:=encBin) encBinP (Automatic.Poly.comp Automatic.Poly.list_length ho)
  have gates := Automatic.Poly.list_flatMap (f:=fun a t => gateOutput (p a) (n a) t)
    (gateOutputP (Automatic.Poly.comp hp Automatic.Poly.fst) (Automatic.Poly.comp hn Automatic.Poly.fst) Automatic.Poly.snd) hg
  have outs := Automatic.Poly.list_flatMap (f:=fun a t => wireCode (p a) (n a) t)
    (wireCodeP (Automatic.Poly.comp hp Automatic.Poly.fst) (Automatic.Poly.comp hn Automatic.Poly.fst) Automatic.Poly.snd) ho
  simpa only [packCompiled,List.append_assoc] using cat (Automatic.Poly.comp (f:=encBin) encBinP hn) (cat ng (cat (preloadP hn) (cat gates (cat no outs))))

end ConstrSOSP.Supplement.BinaryCircuit


namespace ConstrSOSP.Supplement.BinaryCircuit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PrefixCircuit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [Coding A]

noncomputable def rawProgram {f : Word → Word} (h : Automatic.Poly f) : PolyProgram id id f :=
  (BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram
theorem word_cook {f : Word → Word} (h : Automatic.Poly f) : CookPvsNP.PolyTimeComputable f := by
  obtain ⟨F,ok,eq⟩ := MetricRuntime.cook_of_program (rawProgram h)
  have e : F = f := funext eq
  exact e ▸ ok

def convertCode (p : Word) (n : ℕ) (raw : Word) : Word :=
  let c := parseCircuit raw
  packCompiled p n c.1 c.2
@[fun_prop] theorem convertCodeP {p raw : A → Word} {n : A → ℕ} (hp : Automatic.Poly p) (hn : Automatic.Poly n) (hr : Automatic.Poly raw) :
    Automatic.Poly (fun a => convertCode (p a) (n a) (raw a)) := by
  have c := Automatic.Poly.comp (f:=parseCircuit) parseCircuitP hr
  exact packCompiledP hp hn (Automatic.Poly.comp Automatic.Poly.fst c) (Automatic.Poly.comp Automatic.Poly.snd c)
theorem convertCode_enc (p : Word) (n : ℕ) (c : PPADSIS.SubexpSIS.Circuit) :
    convertCode p n c.enc = encCircuit (specialize p n c) := by
  unfold convertCode
  rw [parseCircuit_enc]
  exact pack_spec _ _ _

structure Models (p : A → Word) (width : A → List Unit) (f : Word → Word) (c : A → Circuit) : Prop where
  arity : ∀ a, (c a).n = (width a).length
  valid : ∀ a, 0 < (width a).length → (c a).WF
  eval : ∀ (a : A) (x : Word), 0 < (width a).length → x.length = (width a).length → (f (p a ++ x)).length = (width a).length →
    (c a).eval x = f (p a ++ x)

set_option maxHeartbeats 1200000 in
theorem uniform (p : A → Word) (width : A → List Unit) (f : Word → Word)
    (hp : Automatic.Poly p) (hw : Automatic.Poly width) (prog : PolyProgram id id f) :
    ∃ c : A → Circuit, Automatic.Poly (fun a => encCircuit (c a)) ∧ Models p width f c := by
  obtain ⟨C,build,_,spec⟩ := PPADSIS.SubexpSIS.Compile.uniform_circuits prog
  let pins := fun a => (p a).map (fun _ => ())
  let source := fun a => C ((pins a ++ width a).length) (width a).length
  let c := fun a => specialize (p a) (width a).length (source a)
  refine ⟨c,?_,?_,?_,?_⟩
  · have pinP : Automatic.Poly pins := Automatic.Poly.list_map (f:=fun (_ : A) (_ : Bool) => ()) (Automatic.Poly.const ()) hp
    have inp := Automatic.Poly.comp (f:=fun x : List Unit × List Unit => x.1++x.2) Automatic.Poly.list_append (Automatic.Poly.pair pinP hw)
    have old : Automatic.Poly (fun a => (source a).enc) :=
      Automatic.Poly.comp (f:=fun u : List Unit × List Unit => (C u.1.length u.2.length).enc) (g:=fun a => (pins a ++ width a,width a)) build (Automatic.Poly.pair inp hw)
    have cv := convertCodeP hp (Automatic.Poly.comp Automatic.Poly.list_length hw) old
    exact ⟨cv.program.congr _ (fun a => convertCode_enc _ _ _)⟩
  · intro a; rfl
  · intro a h
    obtain ⟨cwf,cin,cout,_,_⟩ := spec (pins a ++ width a).length (width a).length
    exact wf_specialize _ _ _ h cwf (by simpa [source,pins] using cin) cout
  · intro a xs hn hx hf
    obtain ⟨_,_,_,_,eval⟩ := spec (pins a ++ width a).length (width a).length
    change (specialize (p a) (width a).length (source a)).eval xs = _
    rw [← hx,eval_specialize _ _ _ (by omega)]
    exact eval _ (by simp [pins,hx]) hf

private theorem node_digits (xs : Word) : nodeOf xs = 1 + xs.foldr Nat.bit 0 := by
  unfold nodeOf
  congr 1
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [ih,Nat.bit_val,Nat.add_comm]
private theorem test_digits (xs : Word) (i : ℕ) (h : i < xs.length) :
    (xs.foldr Nat.bit 0).testBit i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i (by simpa using h)
theorem node_roundtrip (xs : Word) : nodeBits xs.length (nodeOf xs) = xs := by
  apply List.ext_getElem
  · simp [nodeBits]
  · intro i hi hj
    simp only [nodeBits,List.getElem_ofFn,node_digits,Nat.add_sub_cancel_left]
    exact test_digits xs i hj

omit [Coding A] in
theorem app_spec {p : A → Word} {width : A → List Unit} {f : Word → Word} {c : A → Circuit}
    (model : Models p width f c) (a : A) (xs : Word) (hn : 0 < (width a).length) (hx : xs.length = (width a).length)
    (hf : (f (p a ++ xs)).length = (width a).length) : (c a).app (nodeOf xs) = nodeOf (f (p a ++ xs)) := by
  rw [Circuit.app,model.arity,← hx,node_roundtrip,model.eval a xs hn hx hf]

theorem localPair (p : Word → Word) (width : Word → List Unit) (f g : Word → Word)
    (hp : Automatic.Poly p) (hw : Automatic.Poly width) (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    ∃ cp cg : Word → Circuit, CookPvsNP.PolyTimeComputable (fun s => encCircuit (cp s) ++ encCircuit (cg s)) ∧
      Models p width f cp ∧ Models p width g cg := by
  obtain ⟨cp,ep,mp⟩ := uniform p width f hp hw (rawProgram hf)
  obtain ⟨cg,eg,mg⟩ := uniform p width g hp hw (rawProgram hg)
  exact ⟨cp,cg,word_cook (Automatic.Poly.comp (f:=fun v : Word × Word => v.1++v.2) Automatic.Poly.list_append (Automatic.Poly.pair ep eg)),mp,mg⟩
private structure RawAnswer where
  bits : Word
private instance : Coding RawAnswer := ⟨RawAnswer.bits⟩

theorem decode_tag (extract : Word × Word → Word) (he : Automatic.Poly extract) :
    ∃ V : LocalDescent.PairWord → Word, CookPvsNP.PolyTimeComputable V ∧
      ∀ s t, V (LocalDescent.tag s t) = extract (s,t) := by
  let wrap : Word → RawAnswer := RawAnswer.mk
  have hw : Automatic.Poly wrap := ⟨⟨BooleanLists.unpackProgram.machine,BooleanLists.unpackProgram.time,BooleanLists.unpackProgram.outputs⟩⟩
  exact TaggedVerifier.realizes_pair (fun u => wrap (extract u)) (Automatic.Poly.comp hw he)

theorem reduction (P : TetrisHard.Rows.SearchProblem) (pins : Word → Word) (width : Word → List Unit)
    (potential neighbor : Word → Word) (extract : Word × Word → Word)
    (hpins : Automatic.Poly pins) (hw : Automatic.Poly width) (hp : Automatic.Poly potential)
    (hn : Automatic.Poly neighbor) (he : Automatic.Poly extract)
    (positive : ∀ s, P.valid s → 0 < (width s).length)
    (preserves : ∀ s, P.valid s → ∀ t : Word, t.length = (width s).length →
      (potential (pins s ++ t)).length = (width s).length ∧ (neighbor (pins s ++ t)).length = (width s).length)
    (localOK : ∀ s, P.valid s → ∀ t : Word, t.length = (width s).length →
      nodeOf (potential (pins s ++ t)) ≤ nodeOf (potential (pins s ++ neighbor (pins s ++ t))) →
      P.answer s (extract (s,t))) : CardinalMatching.SearchReduces P LocalOpt := by
  obtain ⟨cp,cg,makePoly,mp,mg⟩ := localPair pins width potential neighbor hpins hw hp hn
  obtain ⟨V,vPoly,Vok⟩ := decode_tag extract he
  refine ⟨_,V,makePoly,vPoly,?_⟩
  intro s ok
  have pos := positive s ok
  have eq := (mp.arity s).trans (mg.arity s).symm
  refine ⟨⟨cp s,cg s,mp.valid s pos,mg.valid s pos,eq,rfl⟩,?_⟩
  intro t ans
  have h := (LocalDescent.answer_of_encoded_iff (mp.valid s pos) (mg.valid s pos) eq t).mp ans
  have len := h.1.trans (mp.arity s)
  obtain ⟨pl,nl⟩ := preserves s ok t len
  have order := h.2
  rw [app_spec mg s t pos len nl,app_spec mp s t pos len pl,
    app_spec mp s _ pos nl (preserves s ok _ nl).1] at order
  change P.answer s (V (LocalDescent.tag s t))
  rw [Vok]
  exact localOK s ok t len order
theorem of_word_functions (P : TetrisHard.Rows.SearchProblem) (width : Word → List Unit)
    (potential neighbor extract : Word × Word → Word)
    (hw : Automatic.Poly width) (hp : Automatic.Poly potential)
    (hn : Automatic.Poly neighbor) (he : Automatic.Poly extract)
    (positive : ∀ s, P.valid s → 0 < (width s).length)
    (preserves : ∀ s, P.valid s → ∀ t : Word, t.length = (width s).length →
      (potential (s,t)).length = (width s).length ∧ (neighbor (s,t)).length = (width s).length)
    (localOK : ∀ s, P.valid s → ∀ t : Word, t.length = (width s).length →
      nodeOf (potential (s,t)) ≤ nodeOf (potential (s,neighbor (s,t))) →
      P.answer s (extract (s,t))) : CardinalMatching.SearchReduces P LocalOpt := by
  let pair := fun w : Word => (NativeCodec.split false w,NativeCodec.split true w)
  have pairP : Automatic.Poly pair := Automatic.Poly.pair (NativeCodec.splitP false) (NativeCodec.splitP true)
  have pairE (s t : Word) : pair (quote s ++ t) = (s,t) := by
    simp [pair,NativeCodec.split,WordTransducer.projecting_pair]
  have quoteP : Automatic.Poly quote := ⟨(BooleanLists.unpackProgram.comp PolyProgram.quote).comp BooleanLists.packProgram⟩
  apply reduction P quote width (potential ∘ pair) (neighbor ∘ pair) extract quoteP hw
    (Automatic.Poly.comp (f:=potential) (g:=pair) hp pairP) (Automatic.Poly.comp (f:=neighbor) (g:=pair) hn pairP) he positive
  · intros s hs t ht
    simpa only [Function.comp_apply,pairE] using preserves s hs t ht
  · intros s hs t ht order
    exact localOK s hs t ht (by simpa only [Function.comp_apply,pairE] using order)
end ConstrSOSP.Supplement.BinaryCircuit

namespace ConstrSOSP.Supplement.BinaryCircuit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.LocalHamiltonian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [Coding A]
def frame (ts : List Unit) (w : Word) :=
  (quote w).take ts.length ++ (ts.drop (quote w).length).map (fun _ => false)
private theorem quote_poly : OAI.MetricKMedian.Binary.Automatic.Poly quote := ⟨(BooleanLists.unpackProgram.comp PolyProgram.quote).comp BooleanLists.packProgram⟩
@[fun_prop] theorem frameP {ts : A → List Unit} {w : A → Word} (ht : OAI.MetricKMedian.Binary.Automatic.Poly ts) (hw : OAI.MetricKMedian.Binary.Automatic.Poly w) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => frame (ts a) (w a)) := by
  have q := OAI.MetricKMedian.Binary.Automatic.Poly.comp quote_poly hw
  have front := Many.takeP q (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_length ht)
  have rest := Many.dropP ht (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_length q)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Word × Word => p.1++p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair front (OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (_ : A) (_ : Unit) => false) (Automatic.Poly.const false) rest))
theorem frame_length (ts : List Unit) (w : Word) : (frame ts w).length = ts.length := by
  simp only [frame,List.length_append,List.length_take,List.length_map,List.length_drop]; omega
theorem frame_read (ts : List Unit) (w : Word) (h : (quote w).length ≤ ts.length) :
    NativeCodec.split false (frame ts w) = w := by
  simp only [frame,List.take_of_length_le h,NativeCodec.split,WordTransducer.projecting_pair,Bool.false_eq_true,if_false]
private theorem quote_len (w : Word) : (quote w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [quote,List.length_cons,ih]; omega
def workspace (payload money : List Unit) := payload ++ payload ++ [()] ++ WordPotential.width money
@[fun_prop] theorem workspaceP {p m : A → List Unit} (hp : OAI.MetricKMedian.Binary.Automatic.Poly p) (hm : OAI.MetricKMedian.Binary.Automatic.Poly m) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => workspace (p a) (m a)) := by
  let cat {f g : A → List Unit} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun v : List Unit × List Unit => v.1++v.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair hf hg)
  exact cat (cat (cat hp hp) (Automatic.Poly.const [()])) (OAI.MetricKMedian.Binary.Automatic.Poly.comp WordPotential.widthP hm)

/-- A rational-cost descent on feasible, variable-length words gives a LocalOpt reduction. -/
theorem of_rational_descent (P : TetrisHard.Rows.SearchProblem) (good : Word → Word → Prop)
    (payload money : Word → List Unit) (repair next output : Word × Word → Word) (cost : Word × Word → ℚ)
    (hpayload : OAI.MetricKMedian.Binary.Automatic.Poly payload) (hmoney : OAI.MetricKMedian.Binary.Automatic.Poly money) (hrepair : OAI.MetricKMedian.Binary.Automatic.Poly repair) (hnext : OAI.MetricKMedian.Binary.Automatic.Poly next)
    (houtput : OAI.MetricKMedian.Binary.Automatic.Poly output) (hcost : OAI.MetricKMedian.Binary.Automatic.Poly cost)
    (repaired : ∀ s, P.valid s → ∀ v, good s (repair (s,v)))
    (fixed : ∀ s, P.valid s → ∀ v, good s v → repair (s,v) = v)
    (stepGood : ∀ s, P.valid s → ∀ v, good s v → good s (next (s,v)))
    (boundState : ∀ s, P.valid s → ∀ v, good s v → v.length ≤ (payload s).length)
    (boundCost : ∀ s, P.valid s → ∀ v, good s v → (encRat (cost (s,v))).length ≤ (money s).length)
    (stationary : ∀ s, P.valid s → ∀ v, good s v → cost (s,v) ≤ cost (s,next (s,v)) → P.answer s (output (s,v))) :
    CardinalMatching.SearchReduces P LocalOpt := by
  let space := fun s => workspace (payload s) (money s)
  let read := fun u : Word × Word => repair (u.1,NativeCodec.split false u.2)
  let input := fun u : Word × Word => (u.1,read u)
  let step := fun u : Word × Word => frame (space u.1) (next (input u))
  let value := fun u : Word × Word => WordPotential.padded (space u.1) (WordPotential.rank (WordPotential.power (money u.1)) (cost (input u)))
  have spaceP : OAI.MetricKMedian.Binary.Automatic.Poly space := workspaceP hpayload hmoney
  have readP : OAI.MetricKMedian.Binary.Automatic.Poly read := OAI.MetricKMedian.Binary.Automatic.Poly.comp hrepair (OAI.MetricKMedian.Binary.Automatic.Poly.pair OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp (NativeCodec.splitP false) OAI.MetricKMedian.Binary.Automatic.Poly.snd))
  have inputP : OAI.MetricKMedian.Binary.Automatic.Poly input := OAI.MetricKMedian.Binary.Automatic.Poly.pair OAI.MetricKMedian.Binary.Automatic.Poly.fst readP
  have stepP : OAI.MetricKMedian.Binary.Automatic.Poly step := frameP (OAI.MetricKMedian.Binary.Automatic.Poly.comp spaceP OAI.MetricKMedian.Binary.Automatic.Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.comp hnext inputP)
  have valueP : OAI.MetricKMedian.Binary.Automatic.Poly value := WordPotential.paddedP (OAI.MetricKMedian.Binary.Automatic.Poly.comp spaceP OAI.MetricKMedian.Binary.Automatic.Poly.fst)
    (WordPotential.rankP (OAI.MetricKMedian.Binary.Automatic.Poly.comp WordPotential.powerP (OAI.MetricKMedian.Binary.Automatic.Poly.comp hmoney OAI.MetricKMedian.Binary.Automatic.Poly.fst)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp hcost inputP))
  apply of_word_functions P space value step (output ∘ input) spaceP valueP stepP (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=output) (g:=input) houtput inputP)
  · intro s _; simp [space,workspace,WordPotential.width]
  · intro s _ t _
    exact ⟨WordPotential.padded_length _ _,frame_length _ _⟩
  · intro s hs t _ order
    let v := read (s,t)
    have hv : good s v := repaired _ hs _
    have hn := stepGood s hs v hv
    have toState : read (s,step (s,t)) = next (s,v) := by
      have room : (quote (next (s,v))).length ≤ (space s).length := by
        rw [quote_len]
        have len := boundState s hs _ hn
        simp only [space,workspace,List.length_append,List.length_cons,List.length_nil]
        omega
      change repair (s,NativeCodec.split false (frame (space s) (next (s,v)))) = _
      rw [frame_read _ _ room,fixed s hs _ hn]
    change nodeOf (WordPotential.padded (space s) (WordPotential.rank (WordPotential.power (money s)) (cost (s,v)))) ≤
      nodeOf (WordPotential.padded (space s) (WordPotential.rank (WordPotential.power (money s)) (cost (s,read (s,step (s,t)))))) at order
    rw [toState] at order
    have room : (WordPotential.width (money s)).length ≤ (space s).length := by
      simp only [space,workspace,List.length_append,List.length_cons,List.length_nil]; omega
    exact stationary _ hs v hv ((WordPotential.padded_order _ _ _ _ room (boundCost s hs v hv) (boundCost s hs _ hn)).mp order)
end ConstrSOSP.Supplement.BinaryCircuit
end

-- SuppMachineStep
section
namespace ConstrSOSP.Supplement.NativeMachine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev Entry := ℕ × ℕ × Bool
abbrev Header := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ)
abbrev Data := Header × List (List Entry)
abbrev State := ℕ × List ℕ × ℕ × List ℕ
abbrev Word := List Bool

def symbol {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1
def encodeEntry (M : MCode) (s : Fin M.q) (a : Option (Fin M.g)) : Entry :=
  let e := M.δ s a
  (e.1.val, symbol e.2.1, decide (e.2.2 = CookPvsNP.Move.right))
def description (M : MCode) : Data :=
  (((M.g,M.q),(M.q₀.val,M.qa.val,M.qr.val),(M.i0.val,M.i1.val)),
     List.ofFn fun s => encodeEntry M s none :: List.ofFn fun i => encodeEntry M s (some i))

def snapshot (M : MCode) (c : CookPvsNP.Cfg (Fin M.g) (Fin M.q)) : State :=
  (c.state.val,c.left.map symbol,symbol c.head,c.right.map symbol)

def lookup (m : Data) (s a : ℕ) : Entry :=
  ((m.2[s]?.getD [])[a]?).getD (0,0,false)
@[fun_prop] theorem lookupP {A : Type} [Coding A] {m : A → Data} {s a : A → ℕ}
    (hm : Automatic.Poly m) (hs : Automatic.Poly s) (ha : Automatic.Poly a) : Automatic.Poly (fun x => lookup (m x) (s x) (a x)) :=
  Automatic.Poly.list_getD_comp (0,0,false) (Automatic.Poly.list_getD_comp [] (Automatic.Poly.comp Automatic.Poly.snd hm) hs) ha

theorem lookup_description (M : MCode) (s : Fin M.q) (a : Option (Fin M.g)) :
    lookup (description M) s (symbol a) = encodeEntry M s a := by
  cases a with
  | none => simp [lookup,description,symbol,s.isLt]
  | some a => simp [lookup,description,symbol,s.isLt,a.isLt]

def halted (m : Data) (c : State) := decide (c.1 = m.1.2.1.2.1) || decide (c.1 = m.1.2.1.2.2)
@[fun_prop] theorem haltedP : Automatic.Poly (fun p : Data × State => halted p.1 p.2) := by
  unfold halted; fun_prop

def go (e : Entry) (c : State) : State :=
  let l := c.2.1
  let r := c.2.2.2
  if e.2.2 then (e.1,e.2.1 :: l,r.head?.getD 0,r.tail)
  else (e.1,l.tail,l.head?.getD 0,e.2.1 :: r)
@[fun_prop] theorem goP : Automatic.Poly (fun p : Entry × State => go p.1 p.2) := by
  unfold go
  apply Automatic.Poly.ite (by fun_prop)
  all_goals
    repeat' apply Automatic.Poly.pair
    all_goals first
      | apply Automatic.Poly.comp (f:=fun a : ℕ × List ℕ => a.1 :: a.2) Automatic.Poly.list_cons (Automatic.Poly.pair (by fun_prop) (by fun_prop))
      | apply Automatic.Poly.comp (f:=fun a : List ℕ => a.head?.getD 0) (Automatic.Poly.list_head 0) (by fun_prop)
      | apply Automatic.Poly.comp (f:=@List.tail ℕ) Automatic.Poly.list_tail (by fun_prop)
      | fun_prop
def step (m : Data) (c : State) : State := if halted m c then c else go (lookup m c.1 c.2.2.1) c
@[fun_prop] theorem stepP : Automatic.Poly (fun p : Data × State => step p.1 p.2) := by
  unfold step
  apply Automatic.Poly.ite haltedP Automatic.Poly.snd
  exact Automatic.Poly.comp (f:=fun p : Entry × State => go p.1 p.2) goP (Automatic.Poly.pair (lookupP Automatic.Poly.fst (by fun_prop) (by fun_prop)) Automatic.Poly.snd)

theorem step_description (M : MCode) (c : CookPvsNP.Cfg (Fin M.g) (Fin M.q)) :
    step (description M) (snapshot M c) = snapshot M (M.toTM.step c) := by
  have halts : halted (description M) (snapshot M c) = true ↔ M.toTM.IsHalting c := by
    simp [halted, description, snapshot,CookPvsNP.TM.IsHalting,MCode.toTM,Fin.ext_iff]; grind
  unfold step CookPvsNP.TM.step
  by_cases h : M.toTM.IsHalting c
  · simp [h,halts.mpr h]
  · simp only [h,if_false,if_neg (fun hh => h (halts.mp hh))]
    change go (lookup (description M) c.state (symbol c.head)) (snapshot M c) = _
    rw [lookup_description]
    cases eqn : M.δ c.state c.head with
    | mk q e =>
      rcases e with ⟨z,dir⟩
      cases dir <;> cases hl : c.left <;> cases hr : c.right <;>
        simp [go,snapshot,encodeEntry,MCode.toTM,eqn,hl,hr,symbol]

def init (m : Data) (w : Word) : State :=
  let tape := w.map fun b => if b then m.1.2.2.2+1 else m.1.2.2.1+1
  (m.1.2.1.1,[],tape.head?.getD 0,tape.tail)
@[fun_prop] theorem initP : Automatic.Poly (fun p : Data × Word => init p.1 p.2) := by
  have tp : Automatic.Poly (fun p : Data × Word => p.2.map (fun b => if b then p.1.1.2.2.2 + 1 else p.1.1.2.2.1 + 1)) := by
    apply Automatic.Poly.list_map _ Automatic.Poly.snd
    apply Automatic.Poly.ite Automatic.Poly.snd
    all_goals exact Automatic.Poly.comp (f:=fun z : ℕ × ℕ => z.1+z.2) Automatic.Poly.nat_add (Automatic.Poly.pair (by fun_prop) (Automatic.Poly.const 1))
  unfold init
  exact Automatic.Poly.pair (by fun_prop) (Automatic.Poly.pair (Automatic.Poly.const [])
    (Automatic.Poly.pair (Automatic.Poly.comp (f:=fun a : List ℕ => a.head?.getD 0) (Automatic.Poly.list_head 0) tp)
      (Automatic.Poly.comp (f:=@List.tail ℕ) Automatic.Poly.list_tail tp)))

theorem init_description (M : MCode) (w : Word) :
    init (description M) w = snapshot M (M.toTM.init (w.map M.inSym)) := by
  have one (b : Bool) : (if b then M.i1.val+1 else M.i0.val+1) = symbol (some (M.inSym b)) := by
    cases b <;> rfl
  cases w with
  | nil => rfl
  | cons b ws =>
    cases b <;> simp [init,description,snapshot,CookPvsNP.TM.init,MCode.toTM,MCode.inSym,List.map_map,Function.comp_def,symbol,←one]
    all_goals congr 2; funext b; cases b <;> rfl
end ConstrSOSP.Supplement.NativeMachine
end

-- SuppMachineParse
section
namespace ConstrSOSP.Supplement.NativeMachine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.LocalHamiltonian NativeCodec Many
set_option autoImplicit false
set_option maxHeartbeats 800000

def putEntry (a : Entry) := encBin a.1 ++ encBin a.2.1 ++ [a.2.2]
def readEntry (w : Word) : Entry × Word :=
  let s := natRead w
  let z := natRead s.2
  ((s.1,z.1,z.2.head?.getD false),z.2.tail)
@[fun_prop] theorem readEntryP : Automatic.Poly readEntry := by
  have a : Automatic.Poly (fun w : Word => (natRead w).2) := Automatic.Poly.comp Automatic.Poly.snd natReadP
  have z := Automatic.Poly.comp (f:=natRead) natReadP a
  have rem := Automatic.Poly.comp Automatic.Poly.snd z
  exact Automatic.Poly.pair (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst natReadP)
    (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst z) (Automatic.Poly.comp (f:=fun w : Word => w.head?.getD false) (Automatic.Poly.list_head false) rem)))
    (Automatic.Poly.comp (f:=@List.tail Bool) Automatic.Poly.list_tail rem)
theorem readEntry_enc (e : Entry) (tail : Word) : readEntry (putEntry e ++ tail) = (e,tail) := by
  rcases e with ⟨s,z,v⟩
  simp [putEntry,readEntry,List.append_assoc,natRead_enc]
theorem readEntry_short (w : Word) : (readEntry w).2.length ≤ w.length := by
  have h := (natRead_short (natRead w).2).trans (natRead_short w)
  simp only [readEntry,List.length_tail]
  omega

def fromFields (l : List ℕ) : Header :=
  ((l[0]?.getD 0,l[1]?.getD 0),(l[2]?.getD 0,l[3]?.getD 0,l[4]?.getD 0),(l[5]?.getD 0,l[6]?.getD 0))
@[fun_prop] theorem fromFieldsP : Automatic.Poly fromFields := by
  unfold fromFields
  repeat' apply Automatic.Poly.pair
  all_goals exact Automatic.Poly.list_getD_comp 0 Automatic.Poly.identity (Automatic.Poly.const _)

def headerRead (w : Word) : Header × Word :=
  let a := readMany natRead (List.replicate 7 ()) w
  (fromFields a.1,a.2)
@[fun_prop] theorem headerReadP : Automatic.Poly headerRead := by
  have hr := Automatic.Poly.comp (f:=fun x : List Unit × Word => readMany natRead x.1 x.2) (readManyP natRead natReadP natRead_short) (Automatic.Poly.pair (Automatic.Poly.const (List.replicate 7 ())) (Automatic.Poly.identity (α:=Word)))
  exact Automatic.Poly.pair (Automatic.Poly.comp fromFieldsP (Automatic.Poly.comp Automatic.Poly.fst hr)) (Automatic.Poly.comp Automatic.Poly.snd hr)

def headerFields (h : Header) : List ℕ := [h.1.1,h.1.2,h.2.1.1,h.2.1.2.1,h.2.1.2.2,h.2.2.1,h.2.2.2]
theorem headerRead_enc (h : Header) (tail : Word) : headerRead ((headerFields h).flatMap encBin ++ tail) = (h,tail) := by
  unfold headerRead
  rw [readMany_enc natRead encBin natRead_enc (headerFields h) tail (List.replicate 7 ()) (by simp [headerFields])]
  rcases h with ⟨⟨g,q⟩,⟨s,a,r⟩,z,o⟩
  rfl

def tokens (w : Word) (n : ℕ) := (w.take n).map (fun _ => ())
def groupRows (tokens : List Unit) (width : ℕ) (ts : List Entry) : List (List Entry) :=
  (List.range tokens.length).map fun i => (ts.drop (i*width)).take width
@[fun_prop] theorem tokensP {A : Type} [Coding A] {w : A → Word} {n : A → ℕ} (hw : Automatic.Poly w) (hn : Automatic.Poly n) :
    Automatic.Poly (fun a => tokens (w a) (n a)) :=
  Automatic.Poly.list_map (f:=fun (_ : A) (_ : Bool) => ()) (Automatic.Poly.const ()) (takeP hw hn)
@[fun_prop] theorem groupRowsP {A : Type} [Coding A] {k : A → List Unit} {w : A → ℕ} {ts : A → List Entry}
    (hk : Automatic.Poly k) (hw : Automatic.Poly w) (ht : Automatic.Poly ts) :
    Automatic.Poly (fun a => groupRows (k a) (w a) (ts a)) := by
  unfold groupRows
  apply Automatic.Poly.list_map _ (Automatic.Poly.comp (f:=fun l : List Unit => List.range l.length) Automatic.Poly.list_indices hk)
  apply takeP _ (Automatic.Poly.comp hw Automatic.Poly.fst)
  apply dropP (Automatic.Poly.comp ht Automatic.Poly.fst)
  exact Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1*p.2) Automatic.Poly.nat_mul (Automatic.Poly.pair Automatic.Poly.snd (Automatic.Poly.comp hw Automatic.Poly.fst))

def parse (code : Word) : Data :=
  let h := headerRead code
  let width := h.1.1.1+1
  let q := h.1.1.2
  let ts := readMany readEntry (tokens code (q*width)) h.2
  (h.1,groupRows (tokens code q) width ts.1)
@[fun_prop] theorem parseP : Automatic.Poly parse := by
  have h := Automatic.Poly.comp Automatic.Poly.fst headerReadP
  have g := Automatic.Poly.comp (f:=fun h : Header => h.1.1) (by fun_prop) h
  have q := Automatic.Poly.comp (f:=fun h : Header => h.1.2) (by fun_prop) h
  have width := Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1+p.2) Automatic.Poly.nat_add (Automatic.Poly.pair g (Automatic.Poly.const 1))
  have count := Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1*p.2) Automatic.Poly.nat_mul (Automatic.Poly.pair q width)
  have ts := Automatic.Poly.comp (f:=fun p : List Unit × Word => readMany readEntry p.1 p.2) (readManyP readEntry readEntryP readEntry_short)
    (Automatic.Poly.pair (tokensP Automatic.Poly.identity count) (Automatic.Poly.comp Automatic.Poly.snd headerReadP))
  exact Automatic.Poly.pair h (groupRowsP (tokensP Automatic.Poly.identity q) width (Automatic.Poly.comp Automatic.Poly.fst ts))
end ConstrSOSP.Supplement.NativeMachine
end

-- SuppMachineParseSpec
section
namespace ConstrSOSP.Supplement.NativeMachine
open QAlgorithms.LocalHamiltonian NativeCodec Many
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
private theorem fragment {α : Type} (rows : List (List α)) (width : ℕ) (h : ∀ row ∈ rows, row.length = width)
    (i : ℕ) (hi : i < rows.length) : (rows.flatten.drop (i*width)).take width = rows[i] := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rs ih =>
    have hl := h row (by simp)
    have hrest : ∀ row ∈ rs, row.length = width := fun r hr => h r (List.mem_cons_of_mem _ hr)
    cases i with
    | zero => simpa only [Nat.zero_mul,List.drop_zero,List.flatten_cons,List.getElem_cons_zero] using (List.take_left' (l₂:=rs.flatten) hl)
    | succ i =>
      simp only [List.flatten_cons,Nat.succ_mul,List.drop_append,List.getElem_cons_succ,hl]
      rw [List.drop_eq_nil_of_le (by omega : row.length ≤ i*width+width),List.nil_append]
      simpa using ih hrest i (by simpa using hi)
private theorem groupRows_flat (rs : List (List Entry)) (width : ℕ) (h : ∀ row ∈ rs, row.length = width)
    (ticks : List Unit) (nt : ticks.length = rs.length) : groupRows ticks width rs.flatten = rs := by
  apply List.ext_getElem
  · simp [groupRows,nt]
  · intro j hj hk
    simp only [groupRows,List.getElem_map,List.getElem_range]
    exact fragment rs width h j hk
private theorem flat_length {α : Type} (rs : List (List α)) (width : ℕ) (h : ∀ row ∈ rs, row.length = width) :
    rs.flatten.length = rs.length*width := by
  induction rs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatten_cons,List.length_append,h a (by simp),List.length_cons,Nat.succ_mul,
      ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    omega

theorem description_code (M : MCode) :
    encMCode M = (headerFields (description M).1).flatMap encBin ++ (description M).2.flatten.flatMap putEntry := by
  simp only [encMCode,description,headerFields,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    List.ofFn_eq_map,← List.flatMap_def,List.flatMap_assoc,List.flatMap_map,putEntry,encodeEntry]
  repeat' apply congrArg (List.append _)
  apply List.flatMap_congr
  intro s _
  cases h : (M.δ s none).2.1 <;>
    simp only [h,symbol,List.append_assoc] <;>
    repeat' apply congrArg (List.append _)
  all_goals
    apply List.flatMap_congr
    intro i _
    cases z : (M.δ s (some i)).2.1 <;> simp [z,symbol]

private theorem sufficient (xs : List Entry) : xs.length ≤ (xs.flatMap putEntry).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,putEntry]
    omega

theorem parse_description (M : MCode) : parse (encMCode M) = description M := by
  let D := description M
  let code := encMCode M
  have width : ∀ row ∈ D.2, row.length = M.g+1 := by
    intro row hr
    change row ∈ List.ofFn (fun s => encodeEntry M s none :: List.ofFn (fun i => encodeEntry M s (some i))) at hr
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hr
    simp
  have dim : D.2.length = M.q := by simp [D,description]
  have count := flat_length D.2 _ width
  rw [dim] at count
  have table_le : M.q*(M.g+1) ≤ code.length := by
    rw [← count]
    exact (sufficient D.2.flatten).trans (by simp [code, description_code M, D])
  have q_le : M.q ≤ code.length := (by nlinarith : M.q ≤ M.q*(M.g+1)).trans table_le
  have header : headerRead code = (D.1,D.2.flatten.flatMap putEntry) := by
    rw [show code = _ from description_code M,headerRead_enc]
  have nToken (k : ℕ) (hk : k ≤ code.length) : (tokens code k).length = k := by simp [tokens,Nat.min_eq_left hk]
  have rd : readMany readEntry (tokens code (M.q*(M.g+1))) (D.2.flatten.flatMap putEntry) = (D.2.flatten, []) := by
    have ok := readMany_enc readEntry putEntry readEntry_enc D.2.flatten [] (tokens code (M.q*(M.g+1)))
      ((nToken _ table_le).trans count.symm)
    simpa only [List.append_nil] using ok
  change parse code = D
  unfold parse
  rw [header]
  change (D.1,groupRows (tokens code M.q) (M.g+1) (readMany readEntry (tokens code (M.q*(M.g+1))) (D.2.flatten.flatMap putEntry)).1) = D
  rw [rd, groupRows_flat _ _ width _ ((nToken _ q_le).trans dim.symm)]
end ConstrSOSP.Supplement.NativeMachine
end

-- SuppMachineRun
section
namespace ConstrSOSP.Supplement.NativeMachine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
private theorem state_size (q h : ℕ) (l r : List ℕ) : (enc ((q,l,h,r) : State)).length =
    2*q.bits.length+2*(enc l).length+2*h.bits.length+(enc r).length+3 := by
  change (encodePair Nat.bits (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList Nat.bits))) _).length = _
  simp only [encodePair_length]
  change 2*q.bits.length+1+(2*(enc l).length+1+(2*h.bits.length+1+(enc r).length)) = _
  omega
private theorem tape_cons (k : ℕ) (t : List ℕ) :
    (enc (k::t)).length = 2*k.bits.length+1+(enc t).length := EncodedList.cons_length _ _ _
private theorem data_tail (m : Data) : (enc m.2).length ≤ (enc m).length := by
  change (enc m.2).length ≤ (encodePair enc enc m).length
  simp only [encodePair_length]; omega
private theorem entry_size (e : Entry) : e.1.bits.length + e.2.1.bits.length ≤ (enc e).length := by
  change _ ≤ (encodePair Nat.bits (encodePair Nat.bits encodeBool) e).length
  simp only [encodePair_length]; omega
private theorem lookup_size (m : Data) (s h : ℕ) :
    (lookup m s h).1.bits.length + (lookup m s h).2.1.bits.length ≤ (enc m).length := by
  unfold lookup
  cases hr : m.2[s]? with
  | none => simp
  | some row =>
    simp only [Option.getD_some]
    cases he : row[h]? with
    | none => simp
    | some e =>
      exact (entry_size e).trans ((EncodedList.member_length enc row e (List.mem_of_getElem? he)).trans
        ((EncodedList.member_length enc m.2 row (List.mem_of_getElem? hr)).trans (data_tail m)))

private theorem growth (c : State) (m : Data) :
    (enc (step m c)).length ≤ (enc c).length + 8*(2*(enc m).length+1) := by
  rcases c with ⟨q,l,h,r⟩
  have e := lookup_size m q h
  unfold step
  split
  · omega
  · change (enc (go (lookup m q h) (q,l,h,r))).length ≤ _
    generalize he : lookup m q h = v at e ⊢
    rcases v with ⟨u,b,dir⟩
    cases dir <;> cases l <;> cases r <;>
      simp only [go,Bool.false_eq_true,if_false,if_true,List.tail_nil,List.tail_cons,List.head?_nil,List.head?_cons,
        Option.getD_some,Option.getD_none,state_size,tape_cons,Nat.zero_bits,List.length_nil] at * <;> omega

def run (m : Data) (ticks : List Unit) (c : State) : State := (step m)^[ticks.length] c
@[fun_prop] theorem runP : Automatic.Poly (fun p : (Data × List Unit) × State => run p.1.1 p.1.2 p.2) := by
  have inputs : Automatic.Poly (fun p : (Data × List Unit) × State => p.1.2.map (fun _ => p.1.1)) :=
    Automatic.Poly.list_map (f:=fun (p : (Data × List Unit) × State) (_ : Unit) => p.1.1) (by fun_prop) (by fun_prop)
  have sc : Automatic.Poly (fun x : State × Data => step x.2 x.1) :=
    Automatic.Poly.comp (f:=fun p : Data × State => step p.1 p.2) stepP (Automatic.Poly.pair Automatic.Poly.snd Automatic.Poly.fst)
  let prog := ((inputs.program.fanout (Automatic.Poly.snd (α:=Data × List Unit) (β:=State)).program).comp (sc.program.listFoldLinear default 8 growth))
  refine ⟨prog.congr _ ?_⟩
  rintro ⟨⟨m,t⟩,c⟩
  change (t.map (fun _ => m)).foldl (fun s a => step a s) c = _ 
  induction t generalizing c with
  | nil => rfl
  | cons _ t ih => exact (ih _).trans (Function.iterate_succ_apply _ _ _).symm

theorem run_description (M : MCode) (ticks : List Unit) (c : CookPvsNP.Cfg (Fin M.g) (Fin M.q)) :
    run (description M) ticks (snapshot M c) = snapshot M (M.toTM.run ticks.length c) := by
  unfold run CookPvsNP.TM.run
  induction ticks generalizing c with
  | nil => rfl
  | cons _ ts ih =>
    change (step (description M))^[ts.length] (step _ (snapshot M c)) = snapshot M ((M.toTM.step)^[ts.length] (M.toTM.step c))
    rw [step_description]; exact ih _

end ConstrSOSP.Supplement.NativeMachine
end

-- SuppMachineResult
section
namespace ConstrSOSP.Supplement.NativeMachine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 600000
def trimmed (c : State) : List ℕ :=
  ((c.2.2.1 :: c.2.2.2).reverse.dropWhile (fun z => decide (z = 0))).reverse
@[fun_prop] theorem trimmedP : Automatic.Poly trimmed := by
  have rev : Automatic.Poly (@List.reverse ℕ) := ⟨PolyProgram.listReverse enc 0⟩
  have right := Automatic.Poly.comp (f:=fun p : ℕ × List ℕ => p.1 :: p.2) Automatic.Poly.list_cons
    (Automatic.Poly.pair (show Automatic.Poly (fun c : State => c.2.2.1) by fun_prop) (show Automatic.Poly (fun c : State => c.2.2.2) by fun_prop))
  have back := Automatic.Poly.comp (f:=List.reverse) rev right
  have find : Automatic.Poly (fun c : State => ((c.2.2.1 :: c.2.2.2).reverse).findIdx (fun a => !(decide (a=0)))) :=
    Automatic.Poly.list_findIdx (f:=fun (_ : State) (a : ℕ) => !(decide (a=0)))
      (Automatic.Poly.comp Automatic.Poly.bool_not (Automatic.Poly.nat_eq_comp Automatic.Poly.snd (Automatic.Poly.const 0))) back
  have proc := Automatic.Poly.comp (f:=List.reverse) rev (Many.dropP back find)
  refine ⟨proc.program.congr _ ?_⟩
  intro c
  change ((c.2.2.1 :: c.2.2.2).reverse.drop _).reverse = (List.dropWhile (fun z => decide (z = 0)) (c.2.2.1 :: c.2.2.2).reverse).reverse
  exact congrArg List.reverse List.dropWhile_eq_drop_findIdx_not.symm

def symbolBit (m : Data) (s : ℕ) := decide (s=m.1.2.2.2+1)
def symbolOK (m : Data) (s : ℕ) := symbolBit m s || decide (s=m.1.2.2.1+1)
@[fun_prop] theorem symbolBitP : Automatic.Poly (fun p : Data × ℕ => symbolBit p.1 p.2) := by
  unfold symbolBit
  exact Automatic.Poly.nat_eq_comp Automatic.Poly.snd (Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1+p.2) Automatic.Poly.nat_add (Automatic.Poly.pair (by fun_prop) (Automatic.Poly.const 1)))
@[fun_prop] theorem symbolOKP : Automatic.Poly (fun p : Data × ℕ => symbolOK p.1 p.2) := by
  unfold symbolOK
  apply Automatic.Poly.comp (f:=fun p : Bool × Bool => p.1 || p.2) (g:=fun p : Data × ℕ => (symbolBit p.1 p.2,decide (p.2=p.1.1.2.2.1+1))) Automatic.Poly.bool_or
  exact Automatic.Poly.pair symbolBitP (Automatic.Poly.nat_eq_comp Automatic.Poly.snd (Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1+p.2) Automatic.Poly.nat_add (Automatic.Poly.pair (by fun_prop) (Automatic.Poly.const 1))))

def result (m : Data) (c : State) : Bool × Word :=
  let out := trimmed c
  (halted m c && out.all (symbolOK m),out.map (symbolBit m))
@[fun_prop] theorem resultP : Automatic.Poly (fun p : Data × State => result p.1 p.2) := by
  have pair := Automatic.Poly.pair (Automatic.Poly.fst (α:=Data) (β:=State)) (Automatic.Poly.comp trimmedP Automatic.Poly.snd)
  have allP : Automatic.Poly (fun p : Data × List ℕ => p.2.all (symbolOK p.1)) :=
    ⟨symbolOKP.program.listAllWith 0⟩
  have mapP : Automatic.Poly (fun p : Data × List ℕ => p.2.map (symbolBit p.1)) :=
    ⟨symbolBitP.program.listMapWith 0 false⟩
  exact Automatic.Poly.pair (Automatic.Poly.comp (f:=fun p : Bool × Bool => p.1 && p.2) Automatic.Poly.bool_and (Automatic.Poly.pair haltedP (Automatic.Poly.comp allP pair))) (Automatic.Poly.comp mapP pair)

private theorem drop_blanks {n : ℕ} (xs : List (Option (Fin n))) :
    (xs.map symbol).dropWhile (fun z => decide (z=0)) = (xs.dropWhile Option.isNone).map symbol := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [symbol,ih]
theorem trimmed_snapshot (M : MCode) (c : CookPvsNP.Cfg (Fin M.g) (Fin M.q)) :
    trimmed (snapshot M c) = (M.toTM.output c).map symbol := by
  change ((((c.head::c.right).map symbol).reverse).dropWhile _).reverse = _
  rw [← List.map_reverse,drop_blanks,← List.map_reverse]
  rfl

private theorem hs (M : MCode) (s : Option (Fin M.g)) (i : Fin M.g) : symbol s = i.val+1 ↔ s = some i := by
  cases s <;> simp [symbol,Fin.ext_iff]
private theorem dec_spec (M : MCode) (xs : List (Option (Fin M.g))) (w : Word) :
    M.decodeOut xs = some w ↔
    (xs.map symbol).all (symbolOK (description M)) = true ∧ (xs.map symbol).map (symbolBit (description M)) = w := by
  let bit := fun a : Option (Fin M.g) => symbolBit (description M) (symbol a)
  let ok := fun a : Option (Fin M.g) => symbolOK (description M) (symbol a)
  have one (a : Option (Fin M.g)) :
      (if a = some M.i1 then some true else if a = some M.i0 then some false else none) =
      (if ok a then some (bit a) else none) := by
    dsimp only [ok,bit,symbolOK,symbolBit,description]
    by_cases h1 : a = some M.i1 <;> by_cases h0 : a = some M.i0 <;> simp [hs,h1,h0,M.hi]
  have aux (ys : List (Option (Fin M.g))) : M.decodeOut ys = (if ys.all ok then some (ys.map bit) else none) := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      unfold MCode.decodeOut at ih ⊢
      rw [List.mapM_cons,one,ih]
      cases ha : ok a <;> cases ht : ys.all ok <;> simp [ha,ht]
  rw [aux]
  simp only [List.all_map,List.map_map]
  change (if xs.all ok then some (xs.map bit) else none) = some w ↔ xs.all ok = true ∧ xs.map bit = w
  cases ht : xs.all ok <;> simp

theorem result_spec (M : MCode) (c : CookPvsNP.Cfg (Fin M.g) (Fin M.q)) (out : Word) :
    result (description M) (snapshot M c) = (true,out) ↔ M.toTM.IsHalting c ∧ M.decodeOut (M.toTM.output c) = some out := by
  rw [dec_spec]
  have hl : halted (description M) (snapshot M c) = true ↔ M.toTM.IsHalting c := by
    simp [halted,description,snapshot,CookPvsNP.TM.IsHalting,MCode.toTM,Fin.ext_iff]; grind
  simp only [result,Prod.mk.injEq,Bool.and_eq_true,trimmed_snapshot,hl,and_assoc]

end ConstrSOSP.Supplement.NativeMachine
end

-- SuppMachineEvaluate
section
namespace ConstrSOSP.Supplement.NativeMachine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def unitPow (K : ℕ) (u : List Unit) : List Unit :=
  match K with
  | 0 => [()]
  | k+1 => u.flatMap (fun _ => unitPow k u)
@[fun_prop] theorem unitPowP (K : ℕ) : Automatic.Poly (unitPow K) := by
  induction K with
  | zero => exact Automatic.Poly.const [()]
  | succ k ih =>
    exact Automatic.Poly.list_flatMap (f:=fun u (_ : Unit) => unitPow k u) (Automatic.Poly.comp (f:=unitPow k) ih Automatic.Poly.fst) Automatic.Poly.identity
theorem unitPow_length (K : ℕ) (u : List Unit) : (unitPow K u).length = u.length^K := by
  induction K with
  | zero => rfl
  | succ k ih => simp [unitPow,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

def clock (K : ℕ) (T : List Unit) (w : Word) : List Unit :=
  T.flatMap fun _ => unitPow K (() :: w.map (fun _ => ()))
@[fun_prop] theorem clockP (K : ℕ) : Automatic.Poly (fun p : List Unit × Word => clock K p.1 p.2) := by
  have inp : Automatic.Poly (fun p : List Unit × Word => p.2.map (fun _ => ())) :=
    Automatic.Poly.list_map (f:=fun (_ : List Unit × Word) (_ : Bool) => ()) (Automatic.Poly.const ()) Automatic.Poly.snd
  have succ := Automatic.Poly.comp (f:=fun p : Unit × List Unit => p.1 :: p.2) Automatic.Poly.list_cons (Automatic.Poly.pair (Automatic.Poly.const ()) inp)
  have power := Automatic.Poly.comp (f:=unitPow K) (unitPowP K) succ
  exact Automatic.Poly.list_flatMap (f:=fun (p : List Unit × Word) (_ : Unit) => unitPow K (()::p.2.map (fun _ => ()))) (Automatic.Poly.comp (f:=fun p : List Unit × Word => unitPow K (() :: p.2.map (fun _ => ()))) (g:=fun p : (List Unit × Word) × Unit => p.1) power Automatic.Poly.fst) Automatic.Poly.fst
theorem clock_length (K : ℕ) (T : List Unit) (w : Word) : (clock K T w).length = T.length*(w.length+1)^K := by
  simp [clock,List.length_flatMap,unitPow_length]

def evaluate (K : ℕ) (T : List Unit) (code w : Word) : Bool × Word :=
  let m := parse code
  result m (run m (clock K T w) (init m w))
@[fun_prop] theorem evaluateP {A : Type} [Coding A] (K : ℕ) {T : A → List Unit} {code w : A → Word}
    (hT : Automatic.Poly T) (hc : Automatic.Poly code) (hw : Automatic.Poly w) :
    Automatic.Poly (fun a => evaluate K (T a) (code a) (w a)) := by
  have m := Automatic.Poly.comp (f:=parse) parseP hc
  have t := Automatic.Poly.comp (f:=fun p : List Unit × Word => clock K p.1 p.2) (clockP K) (Automatic.Poly.pair hT hw)
  have c := Automatic.Poly.comp (f:=fun p : Data × Word => init p.1 p.2) initP (Automatic.Poly.pair m hw)
  have r := Automatic.Poly.comp (f:=fun p : (Data × List Unit) × State => run p.1.1 p.1.2 p.2) runP (Automatic.Poly.pair (Automatic.Poly.pair m t) c)
  exact Automatic.Poly.comp (f:=fun p : Data × State => result p.1 p.2) resultP (Automatic.Poly.pair m r)

private theorem evaluate_description (K : ℕ) (T : List Unit) (M : MCode) (w out : Word) :
    evaluate K T (encMCode M) w = (true,out) ↔
      M.toTM.HaltsWithin (T.length*(w.length+1)^K) (w.map M.inSym) ∧
      M.decodeOut (M.toTM.output (M.toTM.run (T.length*(w.length+1)^K) (M.toTM.init (w.map M.inSym)))) = some out := by
  unfold evaluate
  dsimp only
  rw [parse_description,init_description,run_description M (clock K T w) (M.toTM.init (w.map M.inSym)),result_spec,clock_length]
  rfl

theorem evaluate_enc (K : ℕ) (T : List Unit) (M : MCode) (w out : Word) :
    evaluate K T (encMCode M) w = (true,out) ↔ RunOut K T.length (encMCode M) w out := by
  constructor
  · intro h; exact ⟨M,rfl,(evaluate_description K T M w out).mp h⟩
  · rintro ⟨M',eq,h₁,h₂⟩
    rw [eq]; exact (evaluate_description K T M' w out).mpr ⟨h₁,h₂⟩

theorem evaluate_iff (K : ℕ) (T : List Unit) (code w out : Word) (h : ∃ M, code = encMCode M) :
    evaluate K T code w = (true,out) ↔ RunOut K T.length code w out := by
  obtain ⟨M,rfl⟩ := h; exact evaluate_enc K T M w out
end ConstrSOSP.Supplement.NativeMachine
end

-- SuppOutputBudget
section
namespace ConstrSOSP.Supplement.OutputBudget
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
abbrev Word := List Bool
private def allowance (s : Word) (ts : List Unit) : Word :=
  false :: (s.flatMap (fun _ => List.replicate 6 false) ++ ts.flatMap (fun _ => List.replicate 3 false))
private theorem allowanceP {payload : Word → List Unit} (hp : OAI.MetricKMedian.Binary.Automatic.Poly payload) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun s => allowance s (payload s)) := by
  have a := OAI.MetricKMedian.Binary.Automatic.Poly.list_flatMap (f:=fun (_ : Word) (_ : Bool) => List.replicate 6 false) (Automatic.Poly.const _) OAI.MetricKMedian.Binary.Automatic.Poly.identity
  have b := OAI.MetricKMedian.Binary.Automatic.Poly.list_flatMap (f:=fun (_ : Word) (_ : Unit) => List.replicate 3 false) (Automatic.Poly.const _) hp
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Bool × Word => p.1::p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_cons
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const false) (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Word × Word => p.1++p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair a b)))
private theorem input_bound (s v : Word) (ts : List Unit) (hv : v.length ≤ ts.length) :
    (enc (s,v)).length ≤ (allowance s ts).length := by
  change (encodePair enc enc (s,v)).length ≤ _
  simp [encodePair_length,Many.word_length,allowance,List.length_flatMap]
  omega

/-- Any native raw word output on a polynomially bounded state has a unary, uniformly
computable polynomial bound depending only on the instance. -/
theorem bound (payload : Word → List Unit) (hp : OAI.MetricKMedian.Binary.Automatic.Poly payload) (f : Word × Word → Word) (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) :
    ∃ budget : Word → List Unit, OAI.MetricKMedian.Binary.Automatic.Poly budget ∧ ∀ s v : Word, v.length ≤ (payload s).length →
      (f (s,v)).length ≤ (budget s).length := by
  obtain ⟨a,k,b⟩ := CookStack.boundPoly hf.program.sizeBound
  let budget := fun s => NativeMachine.clock k (List.replicate a ()) (allowance s (payload s))
  refine ⟨budget,OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : List Unit × Word => NativeMachine.clock k p.1 p.2)
    (NativeMachine.clockP k) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const _) (allowanceP hp)),?_⟩
  intro s v hv
  have h := (hf.program.length_bound (s,v)).trans (b _)
  rw [Many.word_length] at h
  have u := input_bound s v (payload s) hv
  have vpow := Nat.pow_le_pow_left (Nat.succ_le_succ u) k
  have h' := h.trans (Nat.mul_le_mul_left a vpow)
  change _ ≤ (NativeMachine.clock k (List.replicate a ()) (allowance s (payload s))).length
  rw [NativeMachine.clock_length,List.length_replicate]
  exact (show (f (s,v)).length ≤ 3*(f (s,v)).length by omega).trans h'
end ConstrSOSP.Supplement.OutputBudget
end

-- SuppDescent
section
namespace ConstrSOSP.Supplement

theorem strong_tests_suffice {m d : ℕ} {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {x g : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} {εG εH : ℝ}
    (hx : x ∈ Poly A b)
    (h₁ : ∀ s, x+s ∈ Poly A b → -εG ≤ g ⬝ᵥ s)
    (h₂ : ∀ s, x+s ∈ Poly A b → g ⬝ᵥ s ≤ 0 → -εH ≤ s ⬝ᵥ H.mulVec s) :
    IsSOSP2 A b εG εH x g H :=
  ⟨hx, fun s hs _ => ⟨h₁ s hs,h₂ s hs⟩⟩

theorem step_feasible {m d : ℕ} {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {x s : Fin d → ℝ} {α : ℝ} (hx : x ∈ Poly A b) (hy : x+s ∈ Poly A b)
    (hα : α ∈ Set.Icc (0:ℝ) 1) : x+α • s ∈ Poly A b := by
  intro j
  have h₀ := hx j
  have h₁ := hy j
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at h₁ ⊢
  by_cases hs : 0 ≤ A j ⬝ᵥ s
  · linarith [mul_le_mul_of_nonneg_right hα.2 hs]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hα.1 (le_of_not_ge hs)]

private theorem norm_scale {d : ℕ} (t : ℝ) (s : Fin d → ℝ) :
    ApproxVI.euclNorm (t • s) = |t| * ApproxVI.euclNorm s := by
  simp only [ApproxVI.euclNorm, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem sufficient_decrease {d : ℕ} (x s g gy : Fin d → ℝ) (H Hy : Matrix (Fin d) (Fin d) ℝ)
    (fx fy L L1 L2 e M D α : ℝ) (he : 0 < e) (hα : 0 < α) (hα1 : α ≤ 1)
    (hD : 1 ≤ D) (hM : 0 < M) (h1 : L1 ≤ M) (h2 : L2 ≤ M)
    (hstep : α*M*D^3 ≤ e) (hn : ApproxVI.euclNorm s ≤ D)
    (hfail : g ⬝ᵥ s ≤ -e ∨ (g ⬝ᵥ s ≤ 0 ∧ s ⬝ᵥ H.mulVec s ≤ -e)) :
    Violation L L1 L2 x fx g H (x+α • s) fy gy Hy ∨ fy ≤ fx-α^2*e/3 := by
  by_cases hv : Violation L L1 L2 x fx g H (x+α • s) fy gy Hy
  · exact Or.inl hv
  right
  simp only [Violation, not_or, not_lt] at hv
  have h₁ := hv.2.2.2.1
  have h₂ := hv.2.2.2.2
  have hn₁ : x-(x+α • s) = (-α) • s := by module
  rw [hn₁, norm_scale, abs_neg, abs_of_pos hα, add_sub_cancel_left,
    dotProduct_smul,smul_eq_mul] at h₁
  rw [hn₁, norm_scale, abs_neg, abs_of_pos hα, add_sub_cancel_left,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,dotProduct_smul,smul_eq_mul] at h₂
  simp only [smul_eq_mul] at h₂
  set n := ApproxVI.euclNorm s
  have hn₀ : 0 ≤ n := Real.sqrt_nonneg _
  have hD₀ : 0 ≤ D := by linarith
  have hn₂ := pow_le_pow_left₀ hn₀ hn 2
  have hn₃ := pow_le_pow_left₀ hn₀ hn 3
  have hD₂ : D^2 ≤ D^3 := pow_le_pow_right₀ hD (by decide)
  have b₂ : L1*n^2 ≤ M*D^2 :=
    mul_le_mul h1 hn₂ (sq_nonneg _) hM.le
  have b₃ : L2*n^3 ≤ M*D^3 :=
    mul_le_mul h2 hn₃ (pow_nonneg hn₀ _) hM.le
  rcases hfail with hg | ⟨hg,hH⟩
  · have a₂ := mul_le_mul_of_nonneg_left b₂ (sq_nonneg α)
    have hd₂ := mul_le_mul_of_nonneg_left hD₂ (mul_nonneg hα.le hM.le)
    have hat : α*M*D^2 ≤ e := hd₂.trans hstep
    have hsc := mul_le_mul_of_nonneg_left hat hα.le
    have hg' := mul_le_mul_of_nonneg_left hg hα.le
    have hbudget := mul_le_mul_of_nonneg_right hα1 (mul_nonneg hα.le he.le)
    nlinarith [(abs_le.mp h₁).2]
  · have a₃ := mul_le_mul_of_nonneg_left b₃ (pow_nonneg hα.le 3)
    have hsc := mul_le_mul_of_nonneg_left hstep (sq_nonneg α)
    have hg' := mul_nonpos_of_nonneg_of_nonpos hα.le hg
    have hH' := mul_le_mul_of_nonneg_left hH (sq_nonneg α)
    nlinarith [(abs_le.mp h₂).2]
theorem round_or_violate {d : ℕ} (u v : Fin d → ℝ) (g g' : Fin d → ℝ)
    (H H' : Matrix (Fin d) (Fin d) ℝ) (fu fv initial L L1 L2 Δ : ℝ)
    (hΔ : 0 < Δ) (hdecrease : fu ≤ initial - Δ)
    (hround : L * ApproxVI.euclNorm (u-v) ≤ Δ/4) :
    Violation L L1 L2 u fu g H v fv g' H' ∨ fv < initial := by
  by_cases hv : Violation L L1 L2 u fu g H v fv g' H'
  · exact Or.inl hv
  right
  have hb : |fu-fv| ≤ L*ApproxVI.euclNorm (u-v) :=
    le_of_not_gt (fun h => hv (Or.inl h))
  linarith [(abs_le.mp hb).1]

end ConstrSOSP.Supplement
end

-- SuppFixedStep
section
namespace ConstrSOSP.Supplement.FixedStep
open CardinalMatching

abbrev Vec (d : ℕ) := Fin d → ℚ
abbrev coords {d : ℕ} (q : Vec d) : Fin d → ℝ := fun i => (q i : ℝ)

structure Data (d : ℕ) where
  f : ℚ
  g : Vec d
  H : Matrix (Fin d) (Fin d) ℚ

abbrev mat {d : ℕ} (v : Data d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (v.H i j : ℝ)

abbrev V {d : ℕ} (L L1 L2 : ℚ) (x : Vec d) (a : Data d) (y : Vec d) (b : Data d) :=
  Violation (L:ℝ) L1 L2 (coords x) a.f (coords a.g) (mat a)
    (coords y) b.f (coords b.g) (mat b)

def step {d : ℕ} (x s : Vec d) (α : ℚ) : Vec d := fun i => x i + α*s i

theorem cast_step {d : ℕ} (x s : Vec d) (α : ℚ) :
    coords (step x s α) = coords x + (α:ℝ) • coords s := by
  ext i
  simp [step,coords]

def index {d : ℕ} (δ : ℚ) (y : Vec d) (i : Fin d) : ℤ := round (y i/δ)

def gridpoint {d : ℕ} (δ : ℚ) (k : Fin d → ℤ) : Vec d := fun i => δ*(k i:ℚ)

theorem round_coord {d : ℕ} (δ : ℚ) (y : Vec d) (hδ : 0 < δ) (i : Fin d) :
    |y i-gridpoint δ (index δ y) i| ≤ δ/2 := by
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (y i/δ)) hδ.le
  rw [← abs_of_pos hδ, ← abs_mul] at h
  have eq : δ*(y i/δ) = y i := by field_simp [hδ.ne']
  simp only [abs_of_pos hδ] at h
  rw [mul_sub, eq] at h
  simpa [gridpoint,index,div_eq_mul_inv] using h

theorem index_mem {d : ℕ} (δ R : ℚ) (y : Vec d) (hδ : 0 < δ) (hy : ∀ i, |y i| ≤ R) (i : Fin d) :
    |index δ y i| ≤ ⌈R/δ⌉ + 1 := by
  have h := abs_sub_round (y i/δ)
  have hi := (abs_le.mp (hy i))
  have hb := Int.le_ceil (R / δ)
  have hlo := (div_le_div_iff_of_pos_right hδ).2 hi.2
  have hhi := (div_le_div_iff_of_pos_right hδ).2 hi.1
  rw [neg_div] at hhi
  change |round (y i/δ)| ≤ ⌈R/δ⌉ + 1
  rw [abs_le] at h ⊢
  have h₁ : -(↑⌈R/δ⌉ + 1:ℚ) ≤ ↑(round (y i/δ)) := by linarith
  have h₂ : (↑(round (y i/δ)):ℚ) ≤ ↑⌈R/δ⌉ + 1 := by linarith
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem normE {d : ℕ} (v : Fin d → ℝ) :
    ApproxVI.euclNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  simp [ApproxVI.euclNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs]

private theorem eucl_triangle {d : ℕ} (a b c : Fin d → ℝ) :
    ApproxVI.euclNorm (a-c) ≤ ApproxVI.euclNorm (a-b) + ApproxVI.euclNorm (b-c) := by
  simp only [normE]
  exact norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 a) (WithLp.toLp 2 b) (WithLp.toLp 2 c)

theorem round_error {d : ℕ} (δ : ℚ) (y : Vec d) (hδ : 0 < δ) :
    ApproxVI.euclNorm (coords y-coords (gridpoint δ (index δ y))) ≤ (d:ℝ)*δ/2 := by
  have hδ' : (0:ℝ) ≤ δ := by exact_mod_cast hδ.le
  let v := coords y - coords (gridpoint δ (index δ y))
  have hc (i : Fin d) : |v i| ≤ (δ:ℝ)/2 := by
    change |(y i:ℝ)-(gridpoint δ (index δ y) i:ℝ)| ≤ (δ:ℝ)/2
    exact_mod_cast round_coord δ y hδ i
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin d) _ => hc i
  have hd : (∑ i, |v i|) ≤ d*((δ:ℝ)/2) := by simpa using hs
  have hn : ApproxVI.euclNorm v ≤ ∑ i, |v i| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _),?_⟩
    simpa using (Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin d))) (f := fun i => |v i|) (fun i _ => abs_nonneg _))
  linarith

theorem projected_round_budget {d : ℕ} (δ : ℚ) (y z : Vec d) (L M Δ : ℝ) (hδ : 0 < δ)
    (hL : 0 ≤ L) (hLM : L ≤ M) (hbudget : M*d*(δ:ℝ) ≤ Δ/4)
    (hmin : ApproxVI.euclNorm (coords (gridpoint δ (index δ y))-coords z) ≤
      ApproxVI.euclNorm (coords y-coords (gridpoint δ (index δ y)))) :
    L * ApproxVI.euclNorm (coords y-coords z) ≤ Δ/4 := by
  have ht := eucl_triangle (coords y) (coords (gridpoint δ (index δ y))) (coords z)
  have hb := round_error δ y hδ
  have h : ApproxVI.euclNorm (coords y - coords z) ≤ (d:ℝ)*δ := by linarith
  have hδ' : (0:ℝ) ≤ δ := by exact_mod_cast hδ.le
  calc
    _ ≤ L*((d:ℝ)*δ) := mul_le_mul_of_nonneg_left h hL
    _ ≤ M*((d:ℝ)*δ) := mul_le_mul_of_nonneg_right hLM (by positivity)
    _ ≤ _ := by linarith

end ConstrSOSP.Supplement.FixedStep
end

-- SuppFixedEncoded
section
namespace ConstrSOSP.Supplement.FixedStep
open CardinalMatching

structure Instance (d : ℕ) where
  m : ℕ
  A : Fin m → Vec d
  b : Vec m
  εG : ℚ
  εH : ℚ
  L : ℚ
  L1 : ℚ
  L2 : ℚ
  T : ℕ
  cf : List Bool
  cg : List Bool
  cH : List Bool

abbrev Instance.X {d : ℕ} (I : Instance d) := Poly (fun j => coords (I.A j)) (coords I.b)
def Instance.word {d : ℕ} (I : Instance d) :=
  encInstGen I.εG I.εH I.m d I.A I.b I.L I.L1 I.L2 I.T I.cf I.cg I.cH
abbrev Instance.eval {d : ℕ} (I : Instance d) (K : ℕ) (x : Vec d) (a : Data d) :=
  EvalsD d K I.T I.cf I.cg I.cH x a.f a.g a.H
abbrev pointWord {d : ℕ} (x : Vec d) := false :: encRatVec d x
abbrev pairWord {d : ℕ} (x y : Vec d) := true :: (encRatVec d x ++ encRatVec d y)

theorem point_correct {d K : ℕ} (I : Instance d) (x : Vec d) (a : Data d)
    (eval : I.eval K x a)
    (ok : IsSOSP2 (fun j => coords (I.A j)) (coords I.b) I.εG I.εH (coords x) (coords a.g) (mat a)) :
    (FixedDimSosp2 d K).answer I.word (pointWord x) :=
  ⟨I.εG,I.εH,I.m,d,I.A,I.b,I.L,I.L1,I.L2,I.T,I.cf,I.cg,I.cH,rfl,Or.inl ⟨x,a.f,a.g,a.H,rfl,eval,ok⟩⟩

theorem pair_correct {d K : ℕ} (I : Instance d) (x y : Vec d) (a b : Data d)
    (hx : coords x ∈ I.X) (hy : coords y ∈ I.X) (ea : I.eval K x a) (eb : I.eval K y b)
    (bad : V I.L I.L1 I.L2 x a y b) :
    (FixedDimSosp2 d K).answer I.word (pairWord x y) :=
  ⟨I.εG,I.εH,I.m,d,I.A,I.b,I.L,I.L1,I.L2,I.T,I.cf,I.cg,I.cH,rfl,
    Or.inr ⟨x,y,a.f,b.f,a.g,b.g,a.H,b.H,rfl,hx,hy,ea,eb,bad⟩⟩

/-- Classification of an exact pair of candidate linear and quadratic minimizers. -/
theorem classify {d : ℕ} (I : Instance d) (x s₁ s₂ : Vec d) (a : Data d) (e : ℝ)
    (hx : coords x ∈ I.X) (he₁ : e ≤ I.εG) (he₂ : e ≤ I.εH)
    (hg : ∀ s, coords x+s ∈ I.X → coords a.g ⬝ᵥ coords s₁ ≤ coords a.g ⬝ᵥ s)
    (hfs : coords a.g ⬝ᵥ coords s₂ ≤ 0)
    (hH : ∀ s, coords x+s ∈ I.X → coords a.g ⬝ᵥ s ≤ 0 →
      coords s₂ ⬝ᵥ (mat a).mulVec (coords s₂) ≤ s ⬝ᵥ (mat a).mulVec s) :
    IsSOSP2 (fun j => coords (I.A j)) (coords I.b) I.εG I.εH (coords x) (coords a.g) (mat a) ∨
    coords a.g ⬝ᵥ coords s₁ ≤ -e ∨
      (coords a.g ⬝ᵥ coords s₂ ≤ 0 ∧ coords s₂ ⬝ᵥ (mat a).mulVec (coords s₂) ≤ -e) := by
  by_cases h₁ : -(I.εG:ℝ) ≤ coords a.g ⬝ᵥ coords s₁
  · by_cases h₂ : -(I.εH:ℝ) ≤ coords s₂ ⬝ᵥ (mat a).mulVec (coords s₂)
    · exact Or.inl (strong_tests_suffice hx (fun s hs => h₁.trans (hg s hs))
        (fun s hs hsg => h₂.trans (hH s hs hsg)))
    · exact Or.inr (Or.inr ⟨hfs,by linarith⟩)
  · exact Or.inr (Or.inl (by linarith))

theorem nonterminal {d K : ℕ} (I : Instance d) (x s z : Vec d) (a b c : Data d)
    (e M D : ℝ) (α : ℚ) (hx : coords x ∈ I.X) (hs : coords x + coords s ∈ I.X)
    (hz : coords z ∈ I.X) (ea : I.eval K x a) (eb : I.eval K (step x s α) b) (ec : I.eval K z c)
    (he : 0 < e) (hα : 0 < (α:ℝ)) (hα1 : (α:ℝ) ≤ 1) (hD : 1 ≤ D) (hM : 0 < M)
    (h1 : (I.L1:ℝ) ≤ M) (h2 : (I.L2:ℝ) ≤ M) (hstep : (α:ℝ)*M*D^3 ≤ e)
    (hn : ApproxVI.euclNorm (coords s) ≤ D)
    (hf : coords a.g ⬝ᵥ coords s ≤ -e ∨
      coords a.g ⬝ᵥ coords s ≤ 0 ∧ coords s ⬝ᵥ (mat a).mulVec (coords s) ≤ -e)
    (hr : (I.L:ℝ) * ApproxVI.euclNorm (coords (step x s α)-coords z) ≤ ((α:ℝ)^2*e/3)/4) :
    (FixedDimSosp2 d K).answer I.word (pairWord x (step x s α)) ∨
    (FixedDimSosp2 d K).answer I.word (pairWord (step x s α) z) ∨ c.f < a.f := by
  have hy : coords (step x s α) ∈ I.X := by rw [cast_step]; exact step_feasible hx hs ⟨hα.le,hα1⟩
  have h := sufficient_decrease (coords x) (coords s) (coords a.g) (coords b.g) (mat a) (mat b)
    a.f b.f I.L I.L1 I.L2 e M D α he hα hα1 hD hM h1 h2 hstep hn hf
  rw [← cast_step] at h
  rcases h with bad | dec
  · exact Or.inl (pair_correct I x _ a b hx hy ea eb bad)
  rcases round_or_violate (coords (step x s α)) (coords z) (coords b.g) (coords c.g) (mat b) (mat c)
      b.f c.f a.f I.L I.L1 I.L2 ((α:ℝ)^2*e/3) (by positivity) dec hr with bad | descent
  · exact Or.inr (Or.inl (pair_correct I _ z b c hy hz eb ec bad))
  · exact Or.inr (Or.inr (by exact_mod_cast descent))

end ConstrSOSP.Supplement.FixedStep
end

-- SuppRationalPoly
section
open Filter Topology

namespace ConstrSOSP.Supplement.FixedStep

/-- Simultaneously approximate real numbers by rational linear maps. Linear identities
over the rationals survive approximation, including active equalities in a thin polytope. -/
theorem rational_linear_approx :
    ∃ p : ℕ → ℝ →ₗ[ℚ] ℚ, (∀ᶠ n in atTop, p n 1 = 1) ∧
      ∀ x : ℝ, Tendsto (fun n => (p n x : ℝ)) atTop (𝓝 x) := by
  classical
  let B := Module.Free.chooseBasis ℚ ℝ
  choose seq _ _ seqLim using Real.exists_seq_rat_strictMono_tendsto
  let p (n : ℕ) : ℝ →ₗ[ℚ] ℚ := B.constr ℚ (fun i => seq (B i) n)
  have plim (x : ℝ) : Tendsto (fun n => (p n x:ℝ)) atTop (𝓝 x) := by
    have h : Tendsto (fun n : ℕ => ∑ i ∈ (B.repr x).support, ((B.repr x i:ℚ):ℝ) * (seq (B i) n:ℝ)) atTop
        (𝓝 (∑ i ∈ (B.repr x).support, ((B.repr x i:ℚ):ℝ) * B i)) := by
      apply tendsto_finsetSum
      intro i _
      exact tendsto_const_nhds.mul (seqLim (B i))
    have eqx := B.linearCombination_repr x
    change (∑ i ∈ (B.repr x).support, ((B.repr x i:ℚ):ℝ) * B i) = x at eqx
    rw [eqx] at h
    simpa only [p,Module.Basis.constr_apply,Finsupp.sum,smul_eq_mul,Rat.cast_sum,Rat.cast_mul,
      Finsupp.linearCombination_apply,Rat.smul_def,algebraMap.coe_smul,smul_eq_mul] using h
  refine ⟨fun n => (p n 1)⁻¹ • p n, ?_, ?_⟩
  · have hp := (plim 1).eventually (eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0))
    filter_upwards [hp] with n hn
    simpa [LinearMap.smul_apply, smul_eq_mul,show p n 1 ≠ 0 by exact_mod_cast hn]
  · intro x
    have h := (plim 1).inv₀ one_ne_zero |>.mul (plim x)
    simpa [LinearMap.smul_apply,smul_eq_mul] using h

theorem map_rat (p : ℝ →ₗ[ℚ] ℚ) (h : p 1=1) (q : ℚ) : p q = q := by
  have hr := p.map_smul q (1:ℝ)
  simpa [Rat.smul_def,h] using hr

theorem row_map {d : ℕ} (p : ℝ →ₗ[ℚ] ℚ) (r : Vec d) (z : Fin d → ℝ) :
    p (coords r ⬝ᵥ z) = r ⬝ᵥ fun i => p (z i) := by
  unfold dotProduct
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact p.map_smul (r i) (z i)

theorem preserve_orders (p : ℕ → ℝ →ₗ[ℚ] ℚ) (h : ∀ x : ℝ, Tendsto (fun n => (p n x:ℝ)) atTop (𝓝 x))
    {u v : ℝ} (uv : u ≤ v) : ∀ᶠ n in atTop, p n u ≤ p n v := by
  rcases uv.eq_or_lt with rfl | hlt
  · exact Eventually.of_forall (fun _ => le_rfl)
  · filter_upwards [(h u).eventually_lt (h v) hlt] with n hn
    exact_mod_cast hn.le

theorem map_feasible {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (z : Fin d → ℝ)
    (hz : z ∈ Poly (fun j => coords (A j)) (coords b))
    (p : ℕ → ℝ →ₗ[ℚ] ℚ) (hp : ∀ᶠ n in atTop, p n 1=1)
    (h : ∀ x : ℝ, Tendsto (fun n => (p n x:ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, coords (fun i => p n (z i)) ∈ Poly (fun j => coords (A j)) (coords b) := by
  apply eventually_all.2
  intro j
  filter_upwards [hp,preserve_orders p h (hz j)] with n hn hc
  rw [row_map, map_rat _ hn] at hc
  change (∑ i, (A j i:ℝ) * (p n (z i):ℝ)) ≤ (b j:ℝ)
  exact_mod_cast hc

theorem rational_points_dense {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (z : Fin d → ℝ)
    (hz : z ∈ Poly (fun j => coords (A j)) (coords b)) :
    ∃ f : ℕ → Vec d, (∀ᶠ n in atTop, coords (f n) ∈ Poly (fun j => coords (A j)) (coords b)) ∧
      Tendsto (fun n => coords (f n)) atTop (𝓝 z) := by
  obtain ⟨p,hp,h⟩ := rational_linear_approx
  exact ⟨fun n i => p n (z i),map_feasible A b z hz p hp h,tendsto_pi_nhds.mpr (fun i => h (z i))⟩

end ConstrSOSP.Supplement.FixedStep
end

-- SuppRationalDirection
section
open Filter Topology
namespace ConstrSOSP.Supplement.FixedStep

def rows {d : ℕ} (I : Instance d) (a : Data d) : Fin (I.m+1) → Vec d := Fin.cons a.g I.A
def rhs {d : ℕ} (I : Instance d) (x : Vec d) : Vec (I.m+1) :=
  Fin.cons 0 (fun j => I.b j - I.A j ⬝ᵥ x)

theorem mem_disps {d : ℕ} (I : Instance d) (a : Data d) (x : Vec d) (s : Fin d → ℝ) :
    s ∈ Poly (fun j => coords (rows I a j)) (coords (rhs I x)) ↔
      coords x + s ∈ I.X ∧ coords a.g ⬝ᵥ s ≤ 0 := by
  have hdot (j : Fin I.m) : ((I.A j ⬝ᵥ x:ℚ):ℝ) = coords (I.A j) ⬝ᵥ coords x := by
    simp [dotProduct,coords]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have hr := h j.succ
      change coords (I.A j) ⬝ᵥ s ≤ ((I.b j - I.A j ⬝ᵥ x:ℚ):ℝ) at hr
      rw [Rat.cast_sub,hdot] at hr
      change coords (I.A j) ⬝ᵥ (coords x+s) ≤ (I.b j:ℝ)
      rw [dotProduct_add]
      linarith
    · simpa only [rows,rhs,Fin.cons_zero,coords,Rat.cast_zero] using h 0
  · rintro ⟨h,g⟩ j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [rows,rhs,Fin.cons_zero,coords,Rat.cast_zero] using g
    · have hc := h i
      change coords (I.A i) ⬝ᵥ (coords x+s) ≤ (I.b i:ℝ) at hc
      rw [dotProduct_add] at hc
      change coords (I.A i) ⬝ᵥ s ≤ ((I.b i - I.A i ⬝ᵥ x:ℚ):ℝ)
      rw [Rat.cast_sub,hdot]
      linarith

theorem rational_bad {d : ℕ} (I : Instance d) (x : Vec d) (a : Data d) (hε : 0 < I.εG)
    (hx : coords x ∈ I.X)
    (h : ¬IsSOSP2 (fun j => coords (I.A j)) (coords I.b) I.εG I.εH (coords x) (coords a.g) (mat a)) :
    ∃ s : Vec d, coords x+coords s ∈ I.X ∧ coords a.g ⬝ᵥ coords s ≤ 0 ∧
      (coords a.g ⬝ᵥ coords s < -(I.εG:ℝ) ∨
        coords s ⬝ᵥ (mat a).mulVec (coords s) < -(I.εH:ℝ)) := by
  have neg := h
  simp only [IsSOSP2,hx,true_and,not_forall,not_and_or,not_le] at neg
  obtain ⟨w,hw,_,hf⟩ := neg
  have eg : (0:ℝ) < I.εG := by exact_mod_cast hε
  have hg : coords a.g ⬝ᵥ w ≤ 0 := by rcases hf with h | ⟨h,_⟩ <;> linarith
  have hw' := (mem_disps I a x w).mpr ⟨hw,hg⟩
  obtain ⟨f,feas,lim⟩ := rational_points_dense (rows I a) (rhs I x) w hw'
  have hgrad : Continuous (fun s : Fin d → ℝ => coords a.g ⬝ᵥ s) := by
    unfold dotProduct; fun_prop
  have hcurv : Continuous (fun s : Fin d → ℝ => s ⬝ᵥ (mat a).mulVec s) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have hviol : ∀ᶠ n in atTop, coords a.g ⬝ᵥ coords (f n) < -(I.εG:ℝ) ∨
      coords (f n) ⬝ᵥ (mat a).mulVec (coords (f n)) < -(I.εH:ℝ) := by
    rcases hf with bb | ⟨_,bb⟩
    · filter_upwards [((hgrad.continuousAt.tendsto.comp lim).eventually_lt tendsto_const_nhds bb)] with n hn
      exact Or.inl hn
    · filter_upwards [((hcurv.continuousAt.tendsto.comp lim).eventually_lt tendsto_const_nhds bb)] with n hn
      exact Or.inr hn
  obtain ⟨n,hm,hn⟩ := (feas.and hviol).exists
  obtain ⟨hx',hg'⟩ := (mem_disps I a x _).mp hm
  exact ⟨f n,hx',hg',hn⟩

end ConstrSOSP.Supplement.FixedStep
end

-- SuppRationalQuadratic
section
open Filter Topology
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open FixedStep Matrix

abbrev RVec (d : ℕ) := Fin d → ℝ
abbrev liftMat {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (H i j : ℝ)

def value {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (c x : RVec d) := c ⬝ᵥ x + x ⬝ᵥ H.mulVec x
def slope {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (c x t : RVec d) :=
  c ⬝ᵥ t + t ⬝ᵥ H.mulVec x + x ⬝ᵥ H.mulVec t

theorem line {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (c x t : RVec d) (a : ℝ) :
    value H c (x+a • t) = value H c x + a*slope H c x t + a^2*(t ⬝ᵥ H.mulVec t) := by
  simp only [value,slope,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,add_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

def Tangent {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (x t : RVec d) :=
  ∀ i, coords (A i) ⬝ᵥ x = (b i:ℝ) → coords (A i) ⬝ᵥ t = 0

theorem tangent_feasible {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (x t : RVec d)
    (hx : x ∈ Poly (fun i => coords (A i)) (coords b)) (ht : Tangent A b x t) :
    ∀ᶠ (r : ℝ) in 𝓝 0, x + r • t ∈ Poly (fun i => coords (A i)) (coords b) := by
  apply eventually_all.2
  intro j
  have le := hx j
  by_cases active : coords (A j) ⬝ᵥ x = (b j:ℝ)
  · refine Eventually.of_forall fun r => ?_
    change coords (A j) ⬝ᵥ (x+r • t) ≤ (b j:ℝ)
    simp [dotProduct_add, dotProduct_smul, ht j active,active]
  · have lt : coords (A j) ⬝ᵥ x < (b j:ℝ) := lt_of_le_of_ne le active
    have hc : Continuous (fun r : ℝ => coords (A j) ⬝ᵥ x + r*(coords (A j) ⬝ᵥ t)) := by fun_prop
    have hf := (hc.continuousAt (x := (0:ℝ))).eventually_lt (continuousAt_const (y := (b j:ℝ)))
    filter_upwards [hf (by simpa using lt)] with r hr
    simpa [dotProduct_add, dotProduct_smul,smul_eq_mul] using hr.le

theorem active_stationary {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (x : RVec d)
    (H : Matrix (Fin d) (Fin d) ℝ) (c : RVec d)
    (hx : x ∈ Poly (fun i => coords (A i)) (coords b))
    (xm : IsMinOn (value H c) (Poly (fun i => coords (A i)) (coords b)) x)
    (t : RVec d) (ht : Tangent A b x t) : slope H c x t = 0 := by
  have feasible := tangent_feasible A b x t hx ht
  let f (r : ℝ) := value H c x + r*slope H c x t + r^2*(t ⬝ᵥ H.mulVec t)
  have localMin : IsLocalMin f 0 := by
    filter_upwards [feasible] with r hr
    change f 0 ≤ f r
    simpa [f, line] using xm hr
  have der : HasDerivAt f (slope H c x t) 0 := by
    have step := ((hasDerivAt_const (0:ℝ) (value H c x)).add ((hasDerivAt_id' (0:ℝ)).mul_const (slope H c x t))).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (t ⬝ᵥ H.mulVec t))
    simpa [f,Pi.add_def] using step
  rw [← der.deriv]
  exact localMin.deriv_eq_zero

theorem same_value {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (c x y : RVec d)
    (h : slope H c x (y-x)=0) (h' : slope H c y (y-x)=0) : value H c y = value H c x := by
  set t := y-x
  have hy : y=x+t := by dsimp [t]; abel
  rw [hy] at h' ⊢
  simp only [value,slope,Matrix.mulVec_add,dotProduct_add,add_dotProduct] at *
  linarith

theorem cast_dot {d : ℕ} (u v : Vec d) : ((u ⬝ᵥ v:ℚ):ℝ) = coords u ⬝ᵥ coords v := by
  simp [dotProduct,coords]

theorem cast_mv {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (u : Vec d) :
    coords (H.mulVec u) = (liftMat H).mulVec (coords u) := by
  ext i; exact cast_dot _ _

theorem slope_affine {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (c t : Vec d) (z : RVec d) :
    slope (liftMat H) (coords c) z (coords t) =
      ((c ⬝ᵥ t:ℚ):ℝ) + coords (Hᵀ.mulVec t + H.mulVec t) ⬝ᵥ z := by
  have h : coords (Hᵀ.mulVec t + H.mulVec t) = (liftMat H)ᵀ.mulVec (coords t) + (liftMat H).mulVec (coords t) := by
    ext i; change ((_+_:ℚ):ℝ) = _ + _
    rw [Rat.cast_add]; exact congrArg₂ _ (congrFun (cast_mv Hᵀ t) i) (congrFun (cast_mv H t) i)
  rw [slope,h,add_dotProduct,cast_dot]
  rw [dotProduct_comm ((liftMat H)ᵀ.mulVec _),Matrix.dotProduct_transpose_mulVec, dotProduct_comm ((liftMat H).mulVec _)]
  ring

noncomputable def shadow {d : ℕ} (p : ℝ →ₗ[ℚ] ℚ) (z : RVec d) : Vec d := fun i => p (z i)

private theorem shadow_dot {d : ℕ} (p : ℝ →ₗ[ℚ] ℚ) (u : Vec d) (z : RVec d) :
    coords u ⬝ᵥ coords (shadow p z) = (p (coords u ⬝ᵥ z):ℝ) := by
  rw [← cast_dot,row_map]
  rfl

/-- A constrained real minimizer has a rational minimizer on its active face. -/
theorem rational_of_real_min {m d : ℕ} (A : Fin m → Vec d) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) (x : RVec d)
    (hx : x ∈ Poly (fun i => coords (A i)) (coords b))
    (xm : IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) x) :
    ∃ y : Vec d, coords y ∈ Poly (fun i => coords (A i)) (coords b) ∧
      value (liftMat H) (coords c) (coords y) = value (liftMat H) (coords c) x := by
  classical
  obtain ⟨p,hp,lim⟩ := rational_linear_approx
  obtain ⟨n,hn,yn⟩ := (hp.and (map_feasible A b x hx p hp lim)).exists
  let y := shadow (p n) x
  have zeroQ (u : Vec d) (tangent : Tangent A b x (coords u)) :
      slope (liftMat H) (coords c) (coords y) (coords u) = 0 := by
    have q := active_stationary A b x _ _ hx xm (coords u) tangent
    rw [slope_affine] at q ⊢
    have qq := congrArg (p n) q
    rw [map_add,map_rat _ hn,map_zero] at qq
    change ((_ ⬝ᵥ _:ℚ):ℝ) + coords _ ⬝ᵥ coords (shadow (p n) x) = 0
    rw [shadow_dot]
    exact_mod_cast qq
  let t := coords y - x
  have tan : Tangent A b x t := by
    intro i hi
    change coords (A i) ⬝ᵥ (coords (shadow (p n) x)-x) = 0
    rw [dotProduct_sub,shadow_dot,hi,map_rat _ hn,sub_self]
  have tan' (k : ℕ) : Tangent A b x (coords (shadow (p k) t)) := by
    intro j hj
    simp [shadow_dot,tan j hj]
  have hcont : Continuous (slope (liftMat H) (coords c) (coords y)) := by
    unfold slope Matrix.mulVec dotProduct; fun_prop
  have hlim : Tendsto (fun k => coords (shadow (p k) t)) atTop (𝓝 t) :=
    tendsto_pi_nhds.mpr (fun j => lim (t j))
  have hh := hcont.continuousAt.tendsto.comp hlim
  have hz : (slope (liftMat H) (coords c) (coords y)) ∘ (fun k => coords (shadow (p k) t)) =
      (fun _ => 0) := funext (fun k => zeroQ _ (tan' k))
  rw [hz] at hh
  exact ⟨y,yn,same_value _ _ x (coords y) (active_stationary _ _ _ _ _ hx xm t tan)
    (tendsto_nhds_unique hh tendsto_const_nhds)⟩

theorem rational_min {m d : ℕ} (A : Fin m → Vec d) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hb : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    ∃ y : Vec d, coords y ∈ Poly (fun i => coords (A i)) (coords b) ∧
      IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) (coords y) := by
  have closed : IsClosed (Poly (fun i => coords (A i)) (coords b)) := by
    unfold Poly
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    unfold dotProduct; fun_prop
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed,hb⟩
  have hcont : Continuous (value (liftMat H) (coords c)) := by
    unfold value Matrix.mulVec dotProduct; fun_prop
  obtain ⟨x,hx,minX⟩ := hc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨y,hy,eq⟩ := rational_of_real_min A b H c x hx minX
  refine ⟨y,hy,?_⟩
  intro z hz
  exact eq.le.trans (minX hz)

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppFixedModels
section
namespace ConstrSOSP.Supplement.FixedStep
open Quadratic Matrix

private theorem distance_objective {d : ℕ} (u : Vec d) (z : RVec d) :
    ApproxVI.euclNorm (coords u-z)^2 =
      value (liftMat (1 : Matrix (Fin d) (Fin d) ℚ)) (coords (fun i => -2*u i)) z
      + ∑ i, (coords u i)^2 := by
  have idM : liftMat (1 : Matrix (Fin d) (Fin d) ℚ) = 1 := by ext i j; simp [liftMat,Matrix.one_apply]; split <;> simp_all
  rw [ApproxVI.euclNorm,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),value,idM,Matrix.one_mulVec]
  simp only [dotProduct,←Finset.sum_add_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [coords]
  ring

/-- Exact rational nearest point; the comparison is with all real feasible points. -/
theorem project_exists {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (u : Vec d)
    (hX : (Poly (fun j => coords (A j)) (coords b)).Nonempty)
    (hb : Bornology.IsBounded (Poly (fun j => coords (A j)) (coords b))) :
    ∃ z : Vec d, coords z ∈ Poly (fun j => coords (A j)) (coords b) ∧
      ∀ y ∈ Poly (fun j => coords (A j)) (coords b),
        ApproxVI.euclNorm (coords u - coords z) ≤ ApproxVI.euclNorm (y - coords u) := by
  obtain ⟨z,hz,hm⟩ := rational_min A b 1 (fun i => -2*u i) hX hb
  refine ⟨z,hz,?_⟩
  intro y hy
  have he : ApproxVI.euclNorm (y-coords u) = ApproxVI.euclNorm (coords u-y) := by
    unfold ApproxVI.euclNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]; ring
  rw [he]
  have hmin := hm hy
  simp only [Set.mem_setOf_eq] at hmin
  have l := distance_objective u (coords z)
  have r := distance_objective u y
  have p : 0 ≤ ApproxVI.euclNorm (coords u - y) := Real.sqrt_nonneg _
  nlinarith

theorem model_pair {d : ℕ} (I : Instance d) (x : Vec d) (a : Data d)
    (hx : coords x ∈ I.X) (bounded : Bornology.IsBounded I.X) :
    ∃ s₁ s₂ : Vec d, coords x+coords s₁ ∈ I.X ∧ coords x+coords s₂ ∈ I.X ∧ coords a.g ⬝ᵥ coords s₂ ≤ 0 ∧
      (∀ s, coords x+s ∈ I.X → coords a.g ⬝ᵥ coords s₁ ≤ coords a.g ⬝ᵥ s) ∧
      ∀ s, coords x+s ∈ I.X → coords a.g ⬝ᵥ s ≤ 0 →
        coords s₂ ⬝ᵥ (mat a).mulVec (coords s₂) ≤ s ⬝ᵥ (mat a).mulVec s := by
  let P := Poly (fun j => coords (rows I a j)) (coords (rhs I x))
  have zero : (0 : RVec d) ∈ P := (mem_disps I a x 0).mpr (by simpa using hx)
  have pb : Bornology.IsBounded P := by
    obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp bounded
    refine Metric.isBounded_iff.mpr ⟨B,?_⟩
    intro y hy z hz
    simpa using hB ((mem_disps I a x y).mp hy).1 ((mem_disps I a x z).mp hz).1
  obtain ⟨u,hu,linear⟩ := rational_min (rows I a) (rhs I x) 0 a.g ⟨0,zero⟩ pb
  obtain ⟨v,hv,quad⟩ := rational_min (rows I a) (rhs I x) a.H 0 ⟨0,zero⟩ pb
  obtain ⟨hxu,hgu⟩ := (mem_disps I a x _).mp hu
  obtain ⟨hxv,hgv⟩ := (mem_disps I a x _).mp hv
  have h0 : liftMat (0 : Matrix (Fin d) (Fin d) ℚ) = 0 := by ext; simp [liftMat]
  have hc : coords (0 : Vec d) = 0 := by ext; simp [coords]
  refine ⟨u,v,hxu,hxv,hgv,?_,?_⟩
  · intro s hs
    by_cases hg : coords a.g ⬝ᵥ s ≤ 0
    · simpa only [Set.mem_setOf_eq,value,h0,Matrix.zero_mulVec,dotProduct_zero,add_zero] using
        linear ((mem_disps I a x s).mpr ⟨hs,hg⟩)
    · exact hgu.trans (le_of_not_ge hg)
  · intro s hs hg
    simpa only [Set.mem_setOf_eq,value,hc,zero_dotProduct,zero_add] using quad ((mem_disps I a x s).mpr ⟨hs,hg⟩)

end ConstrSOSP.Supplement.FixedStep
end

-- SuppFixedTotal
section
open Filter Topology
namespace ConstrSOSP.Supplement.FixedStep

theorem bound_diameter {d : ℕ} (X : Set (Fin d → ℝ)) (h : Bornology.IsBounded X) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ X, ∀ y ∈ X, ApproxVI.euclNorm (x-y) ≤ D := by
  obtain ⟨R,hR,hB⟩ := (Metric.isBounded_iff_exists_ge 0).mp h
  refine ⟨max 1 (d*R),le_max_left _ _,?_⟩
  intro x hx y hy
  have hxy (i : Fin d) : |(x-y) i| ≤ R := by
    simpa [Real.dist_eq] using (dist_le_pi_dist x y i).trans (hB hx hy)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hxy i)
  have hnorm : ApproxVI.euclNorm (x-y) ≤ ∑ i, |(x-y) i| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _),?_⟩
    simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |(x-y) i|) (fun i _ => abs_nonneg _)
  apply le_trans hnorm (le_trans _ (le_max_right _ _))
  simpa using hsum

theorem total_instance {d K : ℕ} (I : Instance d) (hε : 0 < I.εG) (hη : 0 < I.εH)
    (hL : 0 < I.L) (X0 : I.X.Nonempty) (Xb : Bornology.IsBounded I.X)
    (ev : ∀ x : Vec d, coords x ∈ I.X → ∃ a : Data d, I.eval K x a) :
    ∃ t, (FixedDimSosp2 d K).answer I.word t := by
  classical
  by_contra! no
  have nov (x y : Vec d) (a b : Data d) (hx : coords x ∈ I.X) (hy : coords y ∈ I.X)
      (ex : I.eval K x a) (ey : I.eval K y b) : ¬V I.L I.L1 I.L2 x a y b :=
    fun h => no _ (pair_correct I x y a b hx hy ex ey h)
  obtain ⟨D,hd,diam⟩ := bound_diameter I.X Xb
  obtain ⟨w,hw⟩ := X0
  obtain ⟨f,fmem,_⟩ := rational_points_dense I.A I.b w hw
  obtain ⟨i,hi⟩ := fmem.exists
  obtain ⟨f0,ef0⟩ := ev (f i) hi
  let S : Set ℝ := {u | ∃ (x : Vec d) (a : Data d), coords x ∈ I.X ∧ I.eval K x a ∧ (a.f:ℝ)=u}
  have hS : S.Nonempty := ⟨(f0.f:ℝ),f i,f0,hi,ef0,rfl⟩
  have lb : BddBelow S := by
    refine ⟨(f0.f:ℝ)-(I.L:ℝ)*D,?_⟩
    rintro z ⟨x,a,hx,ea,rfl⟩
    have nv := nov (f i) x f0 a hi hx ef0 ea
    have hV : |(f0.f:ℝ)-a.f| ≤ I.L*ApproxVI.euclNorm (coords (f i)-coords x) :=
      le_of_not_gt (fun h => nv (Or.inl h))
    have hL' : (0:ℝ) ≤ I.L := by exact_mod_cast hL.le
    have bd := mul_le_mul_of_nonneg_left (diam _ hi _ hx) hL'
    linarith [(abs_le.mp hV).2]
  let e : ℝ := min I.εG I.εH
  let M : ℝ := max 1 (max I.L1 I.L2)
  have eg : (0:ℝ) < I.εG := by exact_mod_cast hε
  have eh : (0:ℝ) < I.εH := by exact_mod_cast hη
  have he : 0 < e := lt_min eg eh
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₁ : (I.L1:ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (I.L2:ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have hp : 0 < M*D^3 := by positivity
  obtain ⟨α,ha,ha'⟩ := exists_rat_btwn (lt_min (show (0:ℝ)<1 by norm_num) (div_pos he hp))
  have hα : (α:ℝ) ≤ 1 := ha'.le.trans (min_le_left _ _)
  have hbudget : (α:ℝ)*M*D^3 ≤ e := by
    have hp' := (le_div_iff₀ hp).mp (ha'.le.trans (min_le_right _ _))
    linarith
  let Δ := (α:ℝ)^2*e/3
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  obtain ⟨u,⟨x,a,hx,ea,rfl⟩,near⟩ := exists_lt_of_csInf_lt hS (show sInf S < sInf S+Δ by linarith)
  have bad := fun h => no _ (point_correct I x a ea h)
  obtain ⟨s,hs,hg,hfail⟩ := rational_bad I x a hε hx bad
  have norm_s : ApproxVI.euclNorm (coords s) ≤ D := by simpa using diam _ hs _ hx
  have hy : coords (step x s α) ∈ I.X := by rw [cast_step]; exact step_feasible hx hs ⟨ha.le,hα⟩
  obtain ⟨b,eb⟩ := ev _ hy
  have fail : coords a.g ⬝ᵥ coords s ≤ -e ∨
      coords a.g ⬝ᵥ coords s ≤ 0 ∧ coords s ⬝ᵥ (mat a).mulVec (coords s) ≤ -e := by
    rcases hfail with h | h
    · exact Or.inl (h.le.trans (neg_le_neg (min_le_left _ _)))
    · exact Or.inr ⟨hg,h.le.trans (neg_le_neg (min_le_right _ _))⟩
  have step0 := sufficient_decrease (coords x) (coords s) (coords a.g) (coords b.g)
    (mat a) (mat b) a.f b.f I.L I.L1 I.L2 e M D α he ha hα hd hm h₁ h₂ hbudget norm_s fail
  rw [← cast_step] at step0
  have drop := step0.resolve_left (nov x _ a b hx hy ea eb)
  have hb : (b.f:ℝ) ∈ S := ⟨_,b,hy,eb,rfl⟩
  have infle := csInf_le lb hb
  dsimp [Δ] at near
  linarith

theorem fixed_total {d K : ℕ} (s : List Bool) (valid : (FixedDimSosp2 d K).valid s) :
    ∃ t, (FixedDimSosp2 d K).answer s t := by
  obtain ⟨ε,η,m,d',A,b,L,L1,L2,T,cf,cg,cH,rfl,he,hη,hL,_,_,rfl,hX,hB,eval⟩ := valid
  let I : Instance d' := ⟨m,A,b,ε,η,L,L1,L2,T,cf,cg,cH⟩
  refine total_instance I he hη hL hX hB ?_
  intro x hx
  obtain ⟨a,g,H,ok⟩ := eval x hx
  exact ⟨⟨a,g,H⟩,ok⟩

end ConstrSOSP.Supplement.FixedStep
end

-- SuppFixedMesh
section
namespace ConstrSOSP.Supplement.FixedStep

/-- A single finite grid, with a rational descent step and an error budget valid at all states. -/
structure Params {d : ℕ} (I : Instance d) where
  R : ℚ
  δ : ℚ
  α : ℚ
  e : ℝ
  M : ℝ
  D : ℝ
  deltaPos : 0 < δ
  radius : ∀ x : Vec d, coords x ∈ I.X → ∀ i, |x i| ≤ R
  diameter : ∀ x ∈ I.X, ∀ y ∈ I.X, ApproxVI.euclNorm (x-y) ≤ D
  oneD : 1 ≤ D
  ePos : 0 < e
  eG : e ≤ I.εG
  eH : e ≤ I.εH
  mPos : 0 < M
  fLip : (I.L:ℝ) ≤ M
  gLip : (I.L1:ℝ) ≤ M
  hLip : (I.L2:ℝ) ≤ M
  alphaPos : (0:ℝ) < α
  alphaOne : (α:ℝ) ≤ 1
  stepBound : (α:ℝ)*M*D^3 ≤ e
  roundBound : M*d*(δ:ℝ) ≤ ((α:ℝ)^2*e/3)/4

theorem params_exist {d : ℕ} (I : Instance d) (eg : 0 < I.εG) (eh : 0 < I.εH)
    (bounded : Bornology.IsBounded I.X) : Nonempty (Params I) := by
  obtain ⟨B,bound⟩ := isBounded_iff_forall_norm_le.mp bounded
  obtain ⟨R,hR⟩ := exists_nat_ge B
  obtain ⟨D,hD,hd⟩ := bound_diameter I.X bounded
  let e : ℝ := min I.εG I.εH
  let M : ℝ := max 1 (max I.L (max I.L1 I.L2))
  have ePos : 0 < e := lt_min (by exact_mod_cast eg) (by exact_mod_cast eh)
  have mPos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ld : 0 < D := zero_lt_one.trans_le hD
  have mp : 0 < M*D^3 := by positivity
  obtain ⟨α,ha,ha'⟩ := exists_rat_btwn (lt_min (show (0:ℝ)<1 by norm_num) (div_pos ePos mp))
  have Δpos : 0 < (α:ℝ)^2*e/3/4 := by positivity
  have den : 0 < M*(d+1:ℝ) := by positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn (div_pos Δpos den)
  refine ⟨⟨R,δ,α,e,M,D,by exact_mod_cast hδ,?_,hd,hD,ePos,min_le_left _ _,min_le_right _ _,mPos,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    ha,ha'.le.trans (min_le_left _ _),?_,?_⟩⟩
  · intro x hx i
    have h := (norm_le_pi_norm (coords x) i).trans ((bound _ hx).trans hR)
    exact_mod_cast (show |(x i:ℝ)| ≤ R from h)
  · nlinarith [(le_div_iff₀ mp).mp (ha'.le.trans (min_le_right _ _))]
  · have h := (lt_div_iff₀ den).mp hδ'
    have hmd := mul_pos mPos hδ
    nlinarith

abbrev boundIndex {d : ℕ} {I : Instance d} (P : Params I) : ℤ := ⌈P.R/P.δ⌉+1
abbrev State {d : ℕ} {I : Instance d} (P : Params I) :=
  Fin d → Set.Icc (-boundIndex P) (boundIndex P)

def encodeIndex {d : ℕ} {I : Instance d} (P : Params I) (y : Vec d) (hy : coords y ∈ I.X) : State P :=
  fun i => ⟨index P.δ y i,abs_le.mp (index_mem P.δ P.R y P.deltaPos (P.radius y hy) i)⟩

/-- Every state has a rational projected position and evaluated data. From any local minimum
one can recover an encoded SOSP2 or one of the two prescribed violation pairs. -/
theorem finite_descent {d K : ℕ} (I : Instance d) (hL : 0 < I.L) (P : Params I)
    (nonempty : I.X.Nonempty) (bounded : Bornology.IsBounded I.X)
    (ev : ∀ x : Vec d, coords x ∈ I.X → ∃ a : Data d, I.eval K x a) :
    ∃ (position : State P → Vec d) (data : State P → Data d),
      (∀ k, coords (position k) ∈ I.X ∧ I.eval K (position k) (data k)) ∧
      ∀ k, (FixedDimSosp2 d K).answer I.word (pointWord (position k)) ∨
        ∃ (s : Vec d) (hy : coords (step (position k) s P.α) ∈ I.X),
          let y := step (position k) s P.α
          let j := encodeIndex P y hy
          (FixedDimSosp2 d K).answer I.word (pairWord (position k) y) ∨
          (FixedDimSosp2 d K).answer I.word (pairWord y (position j)) ∨ (data j).f < (data k).f := by
  classical
  have project (k : State P) := project_exists I.A I.b (gridpoint P.δ (fun i => (k i:ℤ))) nonempty bounded
  choose pos feasible closest using project
  choose F eval using fun k => ev (pos k) (feasible k)
  refine ⟨pos,F,fun k => ⟨feasible k,eval k⟩,?_⟩
  intro k
  obtain ⟨s₁,s₂,h₁,h₂,hg,low,curv⟩ := model_pair I (pos k) (F k) (feasible k) bounded
  have branch := classify I (pos k) s₁ s₂ (F k) P.e (feasible k) P.eG P.eH low hg curv
  rcases branch with okay | fail
  · exact Or.inl (point_correct I _ _ (eval k) okay)
  right
  have direction : ∃ s : Vec d, coords (pos k) + coords s ∈ I.X ∧
      (coords (F k).g ⬝ᵥ coords s ≤ -P.e ∨
        coords (F k).g ⬝ᵥ coords s ≤ 0 ∧ coords s ⬝ᵥ (mat (F k)).mulVec (coords s) ≤ -P.e) := by
    rcases fail with a | b
    · exact ⟨s₁,h₁,Or.inl a⟩
    · exact ⟨s₂,h₂,Or.inr b⟩
  obtain ⟨s,hs,failure⟩ := direction
  let y := step (pos k) s P.α
  have hy : coords y ∈ I.X := by
    dsimp [y]; rw [cast_step]; exact step_feasible (feasible k) hs ⟨P.alphaPos.le,P.alphaOne⟩
  let j := encodeIndex P y hy
  obtain ⟨b,eb⟩ := ev y hy
  have dist := closest j (coords y) hy
  have loss := projected_round_budget P.δ y (pos j) I.L P.M ((P.α:ℝ)^2*P.e/3) P.deltaPos
    (by exact_mod_cast hL.le) P.fLip P.roundBound dist
  have size : ApproxVI.euclNorm (coords s) ≤ P.D := by simpa using P.diameter _ hs _ (feasible k)
  exact ⟨s,hy,nonterminal I _ s _ (F k) b (F j) P.e P.M P.D P.α (feasible k) hs (feasible j)
    (eval k) eb (eval j) P.ePos P.alphaPos P.alphaOne P.oneD P.mPos P.gLip P.hLip P.stepBound
    size failure loss⟩

end ConstrSOSP.Supplement.FixedStep
end

-- ProjectionSize
section
namespace ConstrSOSP.Supplement.ProjectionSize
open Matrix
variable {m d : ℕ}
abbrev heightOK (B : ℕ) (q : ℚ) := q.num.natAbs ≤ B ∧ q.den ≤ B

theorem multiplier (A : Matrix (Fin m) (Fin d) ℚ) (z : Fin d → ℚ)
    (hz : ∀ u, A *ᵥ u = 0 → z ⬝ᵥ u = 0) : ∃ y, Aᵀ *ᵥ y = z := by
  let h := dotProductEquiv ℚ (Fin d) z
  have mem : h ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr hz
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at mem
  obtain ⟨f,hf⟩ := mem
  obtain ⟨y,rfl⟩ := (dotProductEquiv ℚ (Fin m)).surjective f
  refine ⟨y,dotProduct_eq _ _ (fun x => ?_)⟩
  rw [mulVec_transpose,← dotProduct_mulVec]
  exact LinearMap.congr_fun hf x

theorem small_equalities {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℚ) (b : I → ℚ) (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i j, heightOK B (A i j))
    (hb : ∀ i, heightOK B (b i)) (hf : ∃ u, A *ᵥ u = b) :
    ∃ u, A *ᵥ u = b ∧ ∀ j, heightOK ((Fintype.card J).factorial*(B^((Fintype.card J)+2))^(Fintype.card J)) (u j) := by
  let C : Matrix (I × Bool) J ℚ := fun t j => if t.2 then A t.1 j else - A t.1 j
  let c := fun t : I × Bool => if t.2 then b t.1 else -b t.1
  have ca : ∀ t j, heightOK B (C t j) := by rintro ⟨i,k⟩ j; cases k <;> simpa [C,heightOK] using hA i j
  have cb : ∀ t, heightOK B (c t) := by rintro ⟨i,k⟩; cases k <;> simpa [c,heightOK] using hb i
  have sys (u : J → ℚ) : C *ᵥ u ≤ c ↔ A *ᵥ u = b := by
    constructor
    · intro hu
      ext i
      have a := hu (i,true)
      have b' := hu (i,false)
      change A i ⬝ᵥ u ≤ b i at a
      change (-A i) ⬝ᵥ u ≤ -b i at b'
      rw [neg_dotProduct,neg_le_neg_iff] at b'
      exact le_antisymm a b'
    · rintro eq ⟨i,k⟩
      have e := congrFun eq i
      change A i ⬝ᵥ u = b i at e
      cases k
      · change (-A i) ⬝ᵥ u ≤ -b i
        rw [neg_dotProduct,e]

      · exact e.le
  obtain ⟨w,hw⟩ := hf
  obtain ⟨w',hc,hs⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K:=ℚ) C c hB ca cb ⟨w,(sys w).mpr hw⟩
  exact ⟨w',(sys w').mp hc,hs⟩

theorem closest_size (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (v z : Fin d → ℚ)
    (hz : A *ᵥ z = b) (ht : ∀ u, A *ᵥ u = 0 → (v-z) ⬝ᵥ u = 0)
    (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i j, heightOK B (A i j)) (hb : ∀ i, heightOK B (b i))
    (hv : ∀ j, heightOK B (v j)) :
    ∀ j, heightOK ((d+m).factorial*(B^((d+m)+2))^(d+m)) (z j) := by
  obtain ⟨y,hy⟩ := multiplier A (v-z) ht
  let M := Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℚ) Aᵀ A (0 : Matrix (Fin m) (Fin m) ℚ)
  let f := Sum.elim v b
  have hm : ∀ i j, heightOK B (M i j) := by
    rintro (i|i) (j|j)
    · simp [M,Matrix.fromBlocks,Matrix.one_apply,heightOK]
      split <;> simp [hB, Nat.zero_le]
    · exact hA j i
    · exact hA i j
    · simpa [M,Matrix.fromBlocks,heightOK] using hB
  have hfb : ∀ i, heightOK B (f i) := by rintro (i|i); exact hv i; exact hb i
  have fe : ∃ x, M *ᵥ x = f := by
    refine ⟨Sum.elim z y,?_⟩
    rw [Matrix.fromBlocks_mulVec]
    simp [f,hy,hz]
  obtain ⟨w,hw,hs⟩ := small_equalities M f B hB hm hfb fe
  let x' : Fin d → ℚ := w ∘ Sum.inl
  let y' : Fin m → ℚ := w ∘ Sum.inr
  have we : w = Sum.elim x' y' := by ext j; cases j <;> rfl
  rw [we] at hw
  change (Matrix.fromBlocks _ _ _ _) *ᵥ _ = _ at hw
  rw [Matrix.fromBlocks_mulVec] at hw
  have top : x' + Aᵀ *ᵥ y' = v := by funext i; simpa [f] using congrFun hw (Sum.inl i)
  have bot : A *ᵥ x' = b := by funext i; simpa [f] using congrFun hw (Sum.inr i)
  have ker : A *ᵥ (x'-z) = 0 := by rw [mulVec_sub,bot,hz,sub_self]
  have orth := ht (x'-z) ker
  have ort': (v-x') ⬝ᵥ (x'-z) = 0 := by
    have lhs : v-x' = Aᵀ *ᵥ y' := by rw [←top]; abel
    rw [lhs,mulVec_transpose,← dotProduct_mulVec,ker,dotProduct_zero]
  have diff : (x'-z) ⬝ᵥ (x'-z) = 0 := by
    simp only [sub_dotProduct] at *; linarith
  have equ := sub_eq_zero.mp (dotProduct_self_eq_zero.mp diff)
  intro j
  have hj := hs (Sum.inl j)
  change heightOK _ (x' j) at hj
  simpa [equ] using hj

end ConstrSOSP.Supplement.ProjectionSize
end

-- SuppQuadraticSize
section
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix ProjectionSize

theorem add_height {a b : ℚ} {B : ℕ} (ha : heightOK B a) (hb : heightOK B b) :
    heightOK (2*B^2) (a+b) := by
  let n := a.num*(b.den:ℤ)+b.num*(a.den:ℤ)
  have h₁ : n.natAbs ≤ 2*B^2 := by
    apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul ha.1 hb.2,Nat.mul_le_mul hb.1 ha.2]
  constructor
  · rw [Rat.num_add,Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..))]
    exact (Nat.div_le_self ..).trans h₁
  · rw [Rat.den_add]
    exact (Nat.div_le_self ..).trans (by nlinarith [Nat.mul_le_mul ha.2 hb.2])

abbrev sizeBound (p B : ℕ) := p.factorial*(B^(p+2))^p

theorem mixed {Eq R C : Type} [Fintype Eq] [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C ℚ) (b : R → ℚ) (E : Matrix Eq C ℚ) (e : Eq → ℚ)
    (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i j, heightOK B (A i j)) (hb : ∀ i,heightOK B (b i))
    (hE : ∀ i j,heightOK B (E i j)) (he : ∀ i,heightOK B (e i))
    (w : C → ℚ) (hw : A *ᵥ w ≤ b) (hw' : E *ᵥ w = e) :
    ∃ u, A *ᵥ u ≤ b ∧ E *ᵥ u = e ∧ ∀ j, heightOK (sizeBound (Fintype.card C) B) (u j) := by
  let M : Matrix (R ⊕ (Eq × Bool)) C ℚ :=
    Sum.elim A (fun t j => if t.2 then E t.1 j else -E t.1 j)
  let q : R ⊕ (Eq × Bool) → ℚ := Sum.elim b (fun t => if t.2 then e t.1 else -e t.1)
  have am : ∀ i j,heightOK B (M i j) := by
    rintro (i|⟨i,k⟩) j
    · exact hA i j
    · cases k
      · change heightOK B (-(E i j)); simpa [heightOK] using hE i j
      · exact hE i j
  have bq : ∀ i, heightOK B (q i) := by
    rintro (i|⟨i,k⟩)
    · exact hb i
    · cases k <;> simpa [q,heightOK] using he i
  have iff (u : C → ℚ) : M *ᵥ u ≤ q ↔ A *ᵥ u ≤ b ∧ E *ᵥ u = e := by
    constructor
    · intro h
      refine ⟨fun i => h (Sum.inl i),?_⟩
      ext i
      have neg := h (Sum.inr (i,false))
      change (-E i) ⬝ᵥ u ≤ -e i at neg
      rw [neg_dotProduct,neg_le_neg_iff] at neg
      exact le_antisymm (h (Sum.inr (i,true))) neg
    · rintro ⟨a,v⟩ (i|⟨i,k⟩)
      · exact a i
      · have eq := congrFun v i
        change E i ⬝ᵥ u = e i at eq
        cases k
        · change (-E i) ⬝ᵥ u ≤ -e i
          rw [neg_dotProduct,eq]
        · exact eq.le
  obtain ⟨u,hu,hsize⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℚ) M q hB am bq ⟨w,(iff w).mpr ⟨hw,hw'⟩⟩
  exact ⟨u,((iff u).mp hu).1,((iff u).mp hu).2,hsize⟩

def gradQ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (c x : Vec d) : Vec d := c + (H+Hᵀ) *ᵥ x

theorem slope_gradQ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (c x t : Vec d) :
    slope (liftMat H) (coords c) (coords x) (coords t) = ((gradQ H c x ⬝ᵥ t:ℚ):ℝ) := by
  rw [slope_affine, ← cast_dot, ← Rat.cast_add]
  congr 1
  unfold gradQ
  rw [add_dotProduct,add_dotProduct,Matrix.add_mulVec,add_dotProduct]
  rw [dotProduct_comm (Hᵀ *ᵥ t), Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm (Hᵀ *ᵥ x), Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm (H *ᵥ t),dotProduct_comm (H *ᵥ x)]

theorem small_face {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (E : Matrix (Fin k) (Fin d) ℚ) (e : Vec k) (H : Matrix (Fin d) (Fin d) ℚ) (c x : Vec d)
    (hx : A *ᵥ x ≤ b) (ex : E *ᵥ x = e) (stationary : ∀ t, E *ᵥ t = 0 → gradQ H c x ⬝ᵥ t = 0)
    (B : ℕ) (hB : 1 ≤ B) (ha : ∀ i j,heightOK B (A i j)) (hb : ∀ i,heightOK B (b i))
    (hE : ∀ i j,heightOK B (E i j)) (he : ∀ i,heightOK B (e i))
    (hh : ∀ i j,heightOK B ((H+Hᵀ) i j)) (hc : ∀ i,heightOK B (c i)) :
    ∃ y : Vec d, A *ᵥ y ≤ b ∧ E *ᵥ y = e ∧
      value (liftMat H) (coords c) (coords y) = value (liftMat H) (coords c) (coords x) ∧
      ∀ j, heightOK (sizeBound (d+k) B) (y j) := by
  obtain ⟨lam,hl⟩ := multiplier E (-(gradQ H c x)) (fun u h => by rw [neg_dotProduct,stationary u h,neg_zero])
  let Q := fromBlocks (H+Hᵀ) Eᵀ E (0 : Matrix (Fin k) (Fin k) ℚ)
  let F := fromCols A (0 : Matrix (Fin m) (Fin k) ℚ)
  let q := Sum.elim (-c) e
  have hQ : ∀ i j,heightOK B (Q i j) := by
    rintro (i|i) (j|j)
    · exact hh i j
    · exact hE j i
    · exact hE i j
    · simpa [Q,fromBlocks,heightOK] using hB
  have hF : ∀ i j,heightOK B (F i j) := by
    rintro i (j|j)
    · exact ha i j
    · simpa [F,fromCols,heightOK] using hB
  have hq : ∀ j,heightOK B (q j) := by
    rintro (j|j)
    · simpa [q,heightOK] using hc j
    · exact he j
  have qeq : Q *ᵥ Sum.elim x lam = q := by
    change fromBlocks _ _ _ _ *ᵥ _ = _
    rw [fromBlocks_mulVec]
    have top : (H+Hᵀ) *ᵥ x + Eᵀ *ᵥ lam = -c := by rw [hl,gradQ]; abel
    simp [q,top,ex]
  have fine : F *ᵥ Sum.elim x lam ≤ b := by simpa [F,fromCols_mulVec_sumElim] using hx
  obtain ⟨w,hw,hwe,hsize⟩ := mixed F b Q q B hB hF hb hQ hq (Sum.elim x lam) fine qeq
  let y := w ∘ Sum.inl
  let mu := w ∘ Sum.inr
  have we : w=Sum.elim y mu := by ext i; cases i <;> rfl
  rw [we] at hw hwe
  have fy : A *ᵥ y ≤ b := by simpa [F,fromCols_mulVec_sumElim] using hw
  change fromBlocks _ _ _ _ *ᵥ _ = _ at hwe
  rw [fromBlocks_mulVec] at hwe
  have top : (H+Hᵀ) *ᵥ y + Eᵀ *ᵥ mu = -c := by ext i; simpa [q] using congrFun hwe (Sum.inl i)
  have bot : E *ᵥ y = e := by ext i; simpa [q] using congrFun hwe (Sum.inr i)
  have sy : gradQ H c y = -(Eᵀ *ᵥ mu) := by unfold gradQ; rw [eq_neg_iff_add_eq_zero]; rw [add_assoc,top]; abel
  have ker : E *ᵥ (y-x) = 0 := by rw [mulVec_sub,bot,ex,sub_self]
  have zeroY : gradQ H c y ⬝ᵥ (y-x) = 0 := by rw [sy,neg_dotProduct,mulVec_transpose,←dotProduct_mulVec,ker,dotProduct_zero,neg_zero]
  have diff : coords y - coords x = coords (y-x) := by ext i; simp [coords]
  refine ⟨y,fy,bot,same_value _ _ _ _ ?_ ?_,?_⟩
  · rw [diff,slope_gradQ,stationary _ ker,Rat.cast_zero]
  · rw [diff,slope_gradQ,zeroY,Rat.cast_zero]
  · intro j
    simpa [y,sizeBound] using hsize (Sum.inl j)

theorem small_min {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b)))
    (B : ℕ) (hB : 1 ≤ B) (ha : ∀ i j,heightOK B (A i j)) (hb : ∀ i,heightOK B (b i))
    (hh : ∀ i j,heightOK B (H i j)) (hc : ∀ i,heightOK B (c i)) :
    ∃ y : Vec d, coords y ∈ Poly (fun j => coords (A j)) (coords b) ∧
      IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) (coords y) ∧
      ∀ j,heightOK (sizeBound (d+m) (2*B^2)) (y j) := by
  classical
  obtain ⟨x,hx,xm⟩ := rational_min A b H c hne hbdd
  let active (i : Fin m) := A i ⬝ᵥ x = b i
  let E : Matrix (Fin m) (Fin d) ℚ := fun i => if active i then A i else 0
  let e : Vec m := fun i => if active i then b i else 0
  have af : A *ᵥ x ≤ b := by
    intro i
    have h := hx i
    change coords (A i) ⬝ᵥ coords x ≤ (b i:ℝ) at h
    rw [←cast_dot] at h
    exact_mod_cast h
  have ae : E *ᵥ x = e := by
    ext i
    change (if active i then A i else 0) ⬝ᵥ x = (if active i then b i else 0)
    by_cases h : active i
    · rw [if_pos h,if_pos h]; exact h
    · simp [h]
  have station (t : Vec d) (ht : E *ᵥ t=0) : gradQ H c x ⬝ᵥ t=0 := by
    have ht' : Tangent A b (coords x) (coords t) := by
      intro i hi
      rw [←cast_dot] at hi ⊢
      have hv : active i := by exact_mod_cast hi
      have h := congrFun ht i
      change (if active i then A i else 0) ⬝ᵥ t = 0 at h
      rw [if_pos hv] at h
      exact_mod_cast h
    have h := active_stationary _ _ _ _ _ hx xm (coords t) ht'
    rw [slope_gradQ] at h
    exact_mod_cast h
  have expand : B ≤ 2*B^2 := by nlinarith [Nat.mul_le_mul hB hB, Nat.mul_le_mul_left B hB]
  have enlarge (v : ℚ) (h : heightOK B v) : heightOK (2*B^2) v := ⟨h.1.trans expand,h.2.trans expand⟩
  have he : ∀ i j,heightOK (2*B^2) (E i j) := by
    intro i j
    by_cases h : active i
    · simpa [E,h] using enlarge _ (ha i j)
    · simpa [E,h,heightOK] using hB.trans expand
  have hr : ∀ i,heightOK (2*B^2) (e i) := by
    intro i
    by_cases h : active i
    · simpa [e,h] using enlarge _ (hb i)
    · simpa [e,h,heightOK] using hB.trans expand
  obtain ⟨y,fy,_,val,sm⟩ := small_face A b E e H c x af ae station (2*B^2) (hB.trans expand)
    (fun i j => enlarge _ (ha i j)) (fun i => enlarge _ (hb i)) he hr (fun i j => add_height (hh i j) (hh j i))
    (fun i => enlarge _ (hc i))
  refine ⟨y,?_,fun z hz => val.le.trans (xm hz),sm⟩
  intro i
  change coords (A i) ⬝ᵥ coords y ≤ (b i:ℝ)
  rw [←cast_dot]
  exact_mod_cast fy i

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppQuadraticFaces
section
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix ProjectionSize

/-- At most d indices control the tangent directions of any active face. -/
theorem thin_rows {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (T : Set (Fin m)) :
    ∃ (k : ℕ) (sel : Fin k → Fin m), k ≤ d ∧ Function.Injective sel ∧ (∀ i, sel i ∈ T) ∧
      ∀ t : Vec d, (∀ j, A (sel j) ⬝ᵥ t=0) → ∀ i ∈ T, A i ⬝ᵥ t=0 := by
  classical
  let v := fun i : T => A i.1
  obtain ⟨κ,h,hinj,sp,li⟩ := exists_linearIndependent' ℚ v
  letI : Finite κ := Finite.of_injective h hinj
  letI : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,fun i => (h (e i)).1,?_,Subtype.val_injective.comp (hinj.comp e.injective),
    fun i => (h (e i)).2,?_⟩
  · simpa using li.fintype_card_le_finrank
  intro t vanish i hi
  let f := dotProductEquiv ℚ (Fin d) t
  have inc : Submodule.span ℚ (Set.range (v ∘ h)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change t ⬝ᵥ v (h j) = 0
    rw [dotProduct_comm]
    simpa [e] using vanish ((Fintype.equivFin κ) j)
  rw [sp] at inc
  have mem := inc (Submodule.subset_span (show v ⟨i,hi⟩ ∈ Set.range v from ⟨_,rfl⟩))
  change t ⬝ᵥ A i = 0 at mem
  simpa [dotProduct_comm] using mem

/-- A bounded-size selection of active rows suffices for global optimality, and every solution
of its feasible stationary linear system has the same global objective value. -/
theorem certifying_face {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    ∃ (k : ℕ) (sel : Fin k → Fin m), k ≤ d ∧ Function.Injective sel ∧
      let E : Matrix (Fin k) (Fin d) ℚ := fun i => A (sel i)
      let eqs : Vec k := fun i => b (sel i)
      let constraints := fun (y : Vec d) (lam : Vec k) =>
        A *ᵥ y ≤ b ∧ E *ᵥ y = eqs ∧ Eᵀ *ᵥ lam = gradQ H c y
      (∃ y lam, constraints y lam) ∧
        ∀ y lam, constraints y lam →
          IsMinOn (value (liftMat H) (coords c)) (Poly (fun j => coords (A j)) (coords b)) (coords y) := by
  classical
  obtain ⟨x,hx,xm⟩ := rational_min A b H c hne hbdd
  let T : Set (Fin m) := {i | A i ⬝ᵥ x = b i}
  obtain ⟨k,sel,ks,inj,active,allAct⟩ := thin_rows A T
  let E : Matrix (Fin k) (Fin d) ℚ := fun i => A (sel i)
  let eqs : Vec k := fun i => b (sel i)
  have xeq : E *ᵥ x = eqs := by ext i; exact active i
  have xfeas : A *ᵥ x ≤ b := by
    intro i
    have hc := hx i
    change coords (A i) ⬝ᵥ coords x ≤ (b i:ℝ) at hc
    rw [←cast_dot] at hc
    exact_mod_cast hc
  have xstat (t : Vec d) (ht : E *ᵥ t=0) : gradQ H c x ⬝ᵥ t=0 := by
    have tan : Tangent A b (coords x) (coords t) := by
      intro i hi
      rw [←cast_dot] at hi ⊢
      have hh : i ∈ T := by change A i ⬝ᵥ x = b i; exact_mod_cast hi
      exact_mod_cast allAct t (fun j => congrFun ht j) i hh
    have h := active_stationary _ _ _ _ _ hx xm (coords t) tan
    rw [slope_gradQ] at h
    exact_mod_cast h
  obtain ⟨mult,hl⟩ := multiplier E (gradQ H c x) xstat
  refine ⟨k,sel,ks,inj,⟨x,mult,xfeas,xeq,hl⟩,?_⟩
  intro y mu hm
  obtain ⟨_,ey,mu'⟩ := hm
  have et : E *ᵥ (y-x) = 0 := by rw [mulVec_sub]; change E *ᵥ y - E *ᵥ x = 0; rw [ey,xeq,sub_self]
  have ystat : gradQ H c y ⬝ᵥ (y-x) = 0 := by
    change Eᵀ *ᵥ mu = gradQ H c y at mu'
    rw [←mu',mulVec_transpose,←dotProduct_mulVec,et,dotProduct_zero]
  have diff : coords y - coords x = coords (y-x) := by ext; simp [coords]
  have eq := same_value (liftMat H) (coords c) (coords x) (coords y)
    (by rw [diff,slope_gradQ,xstat _ et,Rat.cast_zero])
    (by rw [diff,slope_gradQ,ystat,Rat.cast_zero])
  intro z hz
  exact eq.le.trans (xm hz)

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppLPVertex
section
open Filter Topology
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix

theorem tangent_curvature {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (x : RVec d)
    (H : Matrix (Fin d) (Fin d) ℝ) (c : RVec d)
    (hx : x ∈ Poly (fun i => coords (A i)) (coords b))
    (xm : IsMinOn (value H c) (Poly (fun i => coords (A i)) (coords b)) x)
    (t : RVec d) (ht : Tangent A b x t) : 0 ≤ t ⬝ᵥ H.mulVec t := by
  have slope0 := active_stationary A b x H c hx xm t ht
  have feas := (tangent_feasible A b x t hx ht).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,pr⟩ := (feas.and pos).exists
  have le : value H c x ≤ value H c (x+r • t) := xm hr
  rw [line,slope0,mul_zero,add_zero] at le
  exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos pr)).mp (by linarith)

def selected {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (sel : Fin d → Fin m) :
    Matrix (Fin d) (Fin d) ℚ := fun i => A (sel i)

noncomputable def vertex {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (sel : Fin d → Fin m) : Vec d :=
  (selected A sel)⁻¹ *ᵥ (b ∘ sel)

/-- A feasible vertex is listed by the m^d square choices of rows, even for
lower-dimensional bounded polyhedra. -/
theorem vertex_exists {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    ∃ sel : Fin d → Fin m, Function.Injective sel ∧ IsUnit (selected A sel).det ∧
      A *ᵥ vertex A b sel ≤ b := by
  classical
  obtain ⟨x,hx,xm⟩ := rational_min A b (-1) 0 hne hbdd
  let T : Set (Fin m) := {i | A i ⬝ᵥ x = b i}
  obtain ⟨k,sel,le,inj,active,allAct⟩ := thin_rows A T
  let E : Matrix (Fin k) (Fin d) ℚ := fun i => A (sel i)
  have ker (t : Vec d) (ht : E *ᵥ t=0) : t=0 := by
    have tan : Tangent A b (coords x) (coords t) := by
      intro i hi
      rw [←cast_dot] at hi ⊢
      have hh : i ∈ T := by change A i ⬝ᵥ x = b i; exact_mod_cast hi
      exact_mod_cast allAct t (fun j => congrFun ht j) i hh
    have h := tangent_curvature _ _ _ _ _ hx xm _ tan
    have hM : liftMat (-1 : Matrix (Fin d) (Fin d) ℚ) = -1 := by
      ext i j; simp [liftMat,one_apply]; split <;> simp_all
    rw [hM, Matrix.neg_mulVec,one_mulVec,dotProduct_neg] at h
    have hn : 0 ≤ coords t ⬝ᵥ coords t := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have hz : coords t ⬝ᵥ coords t = 0 := by linarith
    have hz' := dotProduct_self_eq_zero.mp hz
    ext i
    have h := congrFun hz' i
    change (t i:ℝ) = 0 at h
    exact_mod_cast h
  have injE : Function.Injective E.mulVecLin := by
    intro u v h
    change E *ᵥ u = E *ᵥ v at h
    apply sub_eq_zero.mp (ker (u-v) _)
    rw [mulVec_sub,h,sub_self]
  have card := LinearMap.finrank_le_finrank_of_injective injE
  have dk : d ≤ k := by simpa using card
  have equal := le_antisymm le dk
  subst k
  have unit : IsUnit (selected A sel) := mulVec_injective_iff_isUnit.mp injE
  have det := (selected A sel).isUnit_iff_isUnit_det.mp unit
  have eq : selected A sel *ᵥ x = b ∘ sel := funext active
  have ver : vertex A b sel = x := by rw [vertex,←eq,mulVec_mulVec,(selected A sel).nonsing_inv_mul det,one_mulVec]
  refine ⟨sel,inj,det,?_⟩
  rw [ver]
  intro i
  have hh := hx i
  change coords (A i) ⬝ᵥ coords x ≤ (b i:ℝ) at hh
  rw [←cast_dot] at hh
  exact_mod_cast hh

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppFixedLP
section
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix

/-- Laplace expansion on the first row using rational arithmetic. -/
def detQ : (d : ℕ) → Matrix (Fin d) (Fin d) ℚ → ℚ
  | 0, _ => 1
  | d+1, A => ∑ j : Fin (d+1), (-1:ℚ)^(j:ℕ) * A 0 j * detQ d (A.submatrix Fin.succ j.succAbove)

theorem detQ_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : detQ d A = A.det := by
  induction d with
  | zero => simp [detQ]
  | succ d ih => rw [detQ,Matrix.det_succ_row_zero]; simp [ih]

def cramerPoint {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (s : Fin d → Fin m) : Vec d :=
  let M := selected A s
  fun i => detQ d (M.updateCol i (b ∘ s))/detQ d M

theorem cramer_vertex {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (s : Fin d → Fin m)
    (h : IsUnit (selected A s).det) : cramerPoint A b s = vertex A b s := by
  let M := selected A s
  have form : cramerPoint A b s = (M.det)⁻¹ • M.cramer (b ∘ s) := by
    ext i; simp [cramerPoint,M,detQ_eq,cramer_apply,div_eq_inv_mul]
  have lhs : M *ᵥ cramerPoint A b s = b ∘ s := by rw [form,Matrix.mulVec_smul,mulVec_cramer,smul_smul,inv_mul_cancel₀ h.ne_zero,one_smul]
  have rhs : M *ᵥ vertex A b s = b ∘ s := by
    change M *ᵥ (M⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec,M.mul_nonsing_inv h,one_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr h)) (lhs.trans rhs.symm)

def rowChoices (m : ℕ) : (d : ℕ) → List (Fin d → Fin m)
  | 0 => [Fin.elim0]
  | d+1 => (List.finRange m).flatMap (fun i => (rowChoices m d).map (Fin.cons i))

theorem all_rows {m d : ℕ} (s : Fin d → Fin m) : s ∈ rowChoices m d := by
  induction d with
  | zero => simp [rowChoices,Subsingleton.elim s Fin.elim0]
  | succ d ih =>
    apply List.mem_flatMap.mpr
    refine ⟨s 0,by simp, List.mem_map.mpr ⟨Fin.tail s,ih (Fin.tail s),?_⟩⟩
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem row_count (m d : ℕ) : (rowChoices m d).length = m^d := by
  induction d with
  | zero => simp [rowChoices]
  | succ d ih => simp [rowChoices,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

def boundedLP {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) : Option (Vec d) :=
  ((rowChoices m d).map (cramerPoint A b)).find? (fun x => decide (∀ i : Fin m, A i ⬝ᵥ x ≤ b i))

theorem boundedLP_sound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (x : Vec d)
    (h : boundedLP A b = some x) : A *ᵥ x ≤ b := by
  have test := List.find?_some (p := fun y : Vec d => decide (∀ i : Fin m, A i ⬝ᵥ y ≤ b i)) h
  have ok : ∀ i : Fin m, A i ⬝ᵥ x ≤ b i := of_decide_eq_true test
  exact ok

theorem boundedLP_complete {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    (boundedLP A b).isSome := by
  obtain ⟨s,_,det,feas⟩ := vertex_exists A b hne hbdd
  apply List.find?_isSome.mpr
  refine ⟨cramerPoint A b s,List.mem_map.mpr ⟨s,all_rows s,rfl⟩,?_⟩
  apply decide_eq_true
  rw [cramer_vertex A b s det]
  exact feas

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppVertexHull
section
open Filter Topology
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix

def vertices {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) : List (Vec d) :=
  ((rowChoices m d).map (cramerPoint A b)).filter (fun v => decide (∀ i, A i ⬝ᵥ v ≤ b i))

theorem list_feasible {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) {v : Vec d}
    (h : v ∈ vertices A b) : coords v ∈ Poly (fun i => coords (A i)) (coords b) := by
  have hv := of_decide_eq_true (List.mem_filter.mp h).2
  intro i
  change coords (A i) ⬝ᵥ coords v ≤ (b i:ℝ)
  rw [←cast_dot]
  exact_mod_cast hv i

theorem extreme_listed {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (x : RVec d)
    (xe : x ∈ (Poly (fun j => coords (A j)) (coords b)).extremePoints ℝ) :
    ∃ v ∈ vertices A b, coords v=x := by
  classical
  let X := Poly (fun j => coords (A j)) (coords b)
  have hx : x ∈ X := xe.1
  let T : Set (Fin m) := {i | coords (A i) ⬝ᵥ x = (b i:ℝ)}
  obtain ⟨k,sel,ks,inj,active,allAct⟩ := thin_rows A T
  let E : Matrix (Fin k) (Fin d) ℚ := fun i => A (sel i)
  have ker (t : Vec d) (ht : E *ᵥ t = 0) : t = 0 := by
    have tan : Tangent A b x (coords t) := by
      intro i hi
      rw [←cast_dot]
      exact_mod_cast allAct t (fun j => congrFun ht j) i hi
    have neg : Tangent A b x (-coords t) := by intro i hi; rw [dotProduct_neg,tan i hi,neg_zero]
    have plus := (tangent_feasible A b x (coords t) hx tan).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have minus := (tangent_feasible A b x (-coords t) hx neg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,⟨hp,hm⟩,hr⟩ := ((plus.and minus).and pos).exists
    have mid : x ∈ openSegment ℝ (x+r • coords t) (x+r • (-coords t)) := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      ext i; simp [smul_eq_mul]; ring
    have eq := xe.2 hp hm mid
    ext i
    have e := congrFun eq i
    change x i + r*(t i:ℝ) = x i at e
    have ht' : r*(t i:ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp ht').resolve_left hr.ne'
  have ei : Function.Injective E.mulVecLin := by
    intro u v h
    change E *ᵥ u = E *ᵥ v at h
    exact sub_eq_zero.mp (ker (u-v) (by rw [mulVec_sub,h,sub_self]))
  have dk : d ≤ k := by simpa using LinearMap.finrank_le_finrank_of_injective ei
  have eqk := le_antisymm ks dk
  subst k
  have unit : IsUnit (selected A sel) := mulVec_injective_iff_isUnit.mp ei
  have det := (selected A sel).isUnit_iff_isUnit_det.mp unit
  let v := vertex A b sel
  obtain ⟨p,hp,lim⟩ := rational_linear_approx
  have hlim : Tendsto (fun n => coords (shadow (p n) x)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr (fun i => lim (x i))
  have ev : ∀ᶠ n in atTop, coords (shadow (p n) x) = coords v := by
    filter_upwards [hp] with n hn
    have q (i : Fin d) : A (sel i) ⬝ᵥ shadow (p n) x = b (sel i) := by
      have ac := active i
      change coords (A (sel i)) ⬝ᵥ x = (b (sel i):ℝ) at ac
      have hh := congrArg (p n) ac
      change A (sel i) ⬝ᵥ (fun j => p n (x j)) = b (sel i)
      simpa only [row_map,map_rat _ hn] using hh
    have he : selected A sel *ᵥ shadow (p n) x = b ∘ sel := funext q
    have hv : v = shadow (p n) x := by
      dsimp [v,vertex]; rw [←he,mulVec_mulVec,(selected A sel).nonsing_inv_mul det,one_mulVec]
    rw [hv]
  have ex : x = coords v := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (ev.mono fun _ h => h.symm))
  refine ⟨v,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨sel,all_rows sel,cramer_vertex A b sel det⟩,?_⟩,ex.symm⟩
  apply decide_eq_true
  intro i
  have hc := hx i
  change coords (A i) ⬝ᵥ x ≤ (b i:ℝ) at hc
  rw [ex,←cast_dot] at hc
  exact_mod_cast hc

theorem simplex {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (x : RVec d)
    (bounded : Bornology.IsBounded (Poly (fun j => coords (A j)) (coords b)))
    (hx : x ∈ Poly (fun j => coords (A j)) (coords b)) :
    ∃ (k : ℕ) (v : Fin k → Vec d) (w : Fin k → ℝ), k ≤ d+1 ∧
      (∀ i, v i ∈ vertices A b) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i=1 ∧ (∑ i, w i • coords (v i))=x := by
  classical
  let X := Poly (fun j => coords (A j)) (coords b)
  let S : Set (RVec d) := coords '' (↑(vertices A b).toFinset : Set (Vec d))
  have hS : S.Finite := (vertices A b).toFinset.finite_toSet.image coords
  have closed : IsClosed X := by
    unfold X Poly
    rw [Set.ofPred_forall]; apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    unfold dotProduct; fun_prop
  have convex : Convex ℝ X := by
    intro y hy z hz a a' ha ha' sum i
    have l := hy i
    have r := hz i
    change coords (A i) ⬝ᵥ (a • y + a' • z) ≤ (b i:ℝ)
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    calc
      _ ≤ a*(b i:ℝ)+a'*(b i:ℝ) := add_le_add (mul_le_mul_of_nonneg_left l ha) (mul_le_mul_of_nonneg_left r ha')
      _ = _ := by rw [←add_mul,sum,one_mul]
  have extreme : X.extremePoints ℝ ⊆ S := by
    intro z hz
    obtain ⟨v,hv,eq⟩ := extreme_listed A b z hz
    exact ⟨v,by simpa using hv,eq⟩
  have hull : x ∈ convexHull ℝ S := by
    have cp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed,bounded⟩
    have incl := closure_mono (convexHull_mono (𝕜 := ℝ) extreme)
    rw [closure_convexHull_extremePoints cp convex,(hS.isClosed_convexHull ℝ).closure_eq] at incl
    exact incl hx
  obtain ⟨ι,fi,z,w,hz,ind,hw,ws,zs⟩ := eq_pos_convex_span_of_mem_convexHull hull
  have get (i : ι) : ∃ v ∈ vertices A b, coords v=z i := by
    obtain ⟨v,hv,eq⟩ := hz ⟨i,rfl⟩
    exact ⟨v,by simpa using hv,eq⟩
  choose v hv he using get
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,v ∘ e,w ∘ e,by
    have bd := (vectorSpan ℝ (Set.range z)).finrank_le
    simpa using ind.card_le_finrank_succ.trans (Nat.add_le_add_right bd 1),
    fun i => hv _,fun i => hw _,?_,?_⟩
  · exact (e.sum_comp w).trans ws
  · simp only [Function.comp_apply,he]
    exact (e.sum_comp (fun i => w i • z i)).trans zs

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppNativeVertexCore
section
namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Matrix Quadratic
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Rows := List (List ℚ)
def entries (A : Rows) (i j : ℕ) := (A[i]?.getD [])[j]?.getD (0:ℚ)
def vec (v : List ℚ) (i : ℕ) := v[i]?.getD 0
def rowID (v : List ℕ) (i : ℕ) := v[i]?.getD 0

variable {α β : Type} [Coding α] [Coding β]

theorem entryP {a : α → Rows} {i j : α → ℕ} (ha : Automatic.Poly a) (hi : Automatic.Poly i) (hj : Automatic.Poly j) :
    Automatic.Poly (fun x => entries (a x) (i x) (j x)) :=
  Automatic.Poly.list_getD_comp 0 (Automatic.Poly.list_getD_comp [] ha hi) hj

theorem sumP {ι : Type*} (s : Finset ι) (f : ι → α → ℚ) (hf : ∀ i, Automatic.Poly (f i)) :
    Automatic.Poly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Automatic.Poly.const (α := α) (0:ℚ))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using Automatic.Poly.comp Automatic.Poly.rat_add (Automatic.Poly.pair (hf i) ih)

theorem tupleP [Inhabited β] {d : ℕ} (f : Fin d → α → β) (hf : ∀ i, Automatic.Poly (f i)) :
    Automatic.Poly (fun x => List.ofFn (fun i => f i x)) := by
  induction d with
  | zero => simpa using Automatic.Poly.const (α := α) ([] : List β)
  | succ d ih =>
    simp only [List.ofFn_succ]
    exact Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ)))

theorem detP {d : ℕ} (M : α → Matrix (Fin d) (Fin d) ℚ) (hm : ∀ i j, Automatic.Poly (fun t => M t i j)) :
    Automatic.Poly (fun x => detQ d (M x)) := by
  induction d with
  | zero => exact Automatic.Poly.const _
  | succ d ih =>
    unfold detQ
    apply sumP
    intro i
    exact Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair
      (Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair
        (Automatic.Poly.const ((-1 : ℚ) ^ (i:ℕ))) (hm 0 i)))
      (ih (fun t => (M t).submatrix Fin.succ i.succAbove) (fun a b => hm a.succ (i.succAbove b))))
end ConstrSOSP.Supplement.FixedStep.NativeVertex
end

-- SuppNativeVertices
section
namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Matrix Quadratic
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {α : Type} [Coding α]
def selections (k : ℕ) (indices : List ℕ) : List (List ℕ) :=
  match k with
  | 0 => [[]]
  | k+1 => indices.flatMap fun i => (selections k indices).map (fun rest => i::rest)

theorem selectionsP (k : ℕ) : Automatic.Poly (selections k) := by
  induction k with
  | zero => exact Automatic.Poly.const _
  | succ k ih =>
    change Automatic.Poly (fun l : List ℕ => l.flatMap fun i => (selections k l).map (fun rest => i::rest))
    apply Automatic.Poly.list_flatMap _ Automatic.Poly.identity
    apply Automatic.Poly.list_map _ (Automatic.Poly.comp ih Automatic.Poly.fst)
    exact Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)

def candidate (d : ℕ) (A : Rows) (b : List ℚ) (r : List ℕ) : List ℚ :=
  let M : Matrix (Fin d) (Fin d) ℚ := fun i j => entries A (rowID r i) j
  let rhs : Fin d → ℚ := fun i => vec b (rowID r i)
  List.ofFn fun j => detQ d (M.updateCol j rhs) / detQ d M

theorem candidateP (d : ℕ) {a : α → Rows} {b : α → List ℚ} {r : α → List ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hr : Automatic.Poly r) :
    Automatic.Poly (fun t => candidate d (a t) (b t) (r t)) := by
  let M : α → Matrix (Fin d) (Fin d) ℚ := fun t i j => entries (a t) (rowID (r t) i) j
  let rhs := fun (t : α) (i : Fin d) => vec (b t) (rowID (r t) i)
  have idx (i : Fin d) : Automatic.Poly (fun t => rowID (r t) i) :=
    Automatic.Poly.list_getD_comp 0 hr (Automatic.Poly.const _)
  have matP (i j : Fin d) : Automatic.Poly (fun t => M t i j) := entryP ha (idx i) (Automatic.Poly.const _)
  have rhsP (i : Fin d) : Automatic.Poly (fun t => rhs t i) := Automatic.Poly.list_getD_comp 0 hb (idx i)
  apply tupleP
  intro j
  have upd : Automatic.Poly (fun t => detQ d ((M t).updateCol j (rhs t))) := by
    apply detP
    intro i l
    by_cases eq : l=j
    · subst l
      simpa only [Matrix.updateCol_self] using rhsP i
    · simpa only [Matrix.updateCol_ne eq] using matP i l
  exact Automatic.Poly.comp Automatic.Poly.rat_div (Automatic.Poly.pair upd (detP M matP))
def accepted (d : ℕ) (A : Rows) (b y : List ℚ) : Bool :=
  ((List.range A.length).filter fun i => decide (vec b i < ∑ j : Fin d, entries A i j * vec y j)).isEmpty

theorem acceptedP (d : ℕ) {a : α → Rows} {b y : α → List ℚ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hy : Automatic.Poly y) [Inhabited α] :
    Automatic.Poly (fun t => accepted d (a t) (b t) (y t)) := by
  unfold accepted
  apply Automatic.Poly.comp Automatic.Poly.list_empty
  apply Automatic.Poly.list_filter _ (Automatic.Poly.comp Automatic.Poly.list_indices ha)
  apply Automatic.Poly.rat_lt_comp
  · exact Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hb Automatic.Poly.fst) Automatic.Poly.snd
  · apply sumP; intro j
    exact Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair (entryP (Automatic.Poly.comp ha Automatic.Poly.fst) Automatic.Poly.snd (Automatic.Poly.const _))
      (Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hy Automatic.Poly.fst) (Automatic.Poly.const _)))

def enumerate (d : ℕ) (A : Rows) (b : List ℚ) : Rows :=
  ((selections d (List.range A.length)).map (candidate d A b)).filter (accepted d A b)

theorem enumerateP (d : ℕ) : Automatic.Poly (fun p : Rows × List ℚ => enumerate d p.1 p.2) := by
  unfold enumerate
  apply Automatic.Poly.list_filter (f := fun (p : Rows × List ℚ) y => accepted d p.1 p.2 y) (acceptedP d (by fun_prop) (by fun_prop) (by fun_prop))
  apply Automatic.Poly.list_map (f := fun (p : Rows × List ℚ) r => candidate d p.1 p.2 r) (candidateP d (by fun_prop) (by fun_prop) (by fun_prop))
  have ranges : Automatic.Poly (fun p : Rows × List ℚ => List.range p.1.length) := Automatic.Poly.comp (f := fun a : Rows => List.range a.length) Automatic.Poly.list_indices Automatic.Poly.fst
  exact Automatic.Poly.comp (f := selections d) (selectionsP d) ranges

end ConstrSOSP.Supplement.FixedStep.NativeVertex


namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Quadratic Matrix

def pack {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) := List.ofFn (fun i => List.ofFn (A i))
def indices {m k : ℕ} (s : Fin k → Fin m) := List.ofFn (fun i => (s i).val)

private theorem ix {m d : ℕ} (s : Fin d → Fin m) (i : Fin d) : rowID (indices s) i = s i := by
  simp [rowID,indices]
theorem get_entry {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (i : Fin m) (j : Fin d) :
    entries (pack A) i j = A i j := by simp [entries,pack]
theorem get_vec {d : ℕ} (y : Vec d) (i : Fin d) : vec (List.ofFn y) i = y i := by simp [vec]
theorem candidate_correct {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (s : Fin d → Fin m) :
    candidate d (pack A) (List.ofFn b) (indices s) = List.ofFn (cramerPoint A b s) := by
  unfold candidate cramerPoint
  simp only [ix,get_entry,get_vec,Function.comp_def]
  rfl

theorem select_present {m k : ℕ} (s : Fin k → Fin m) :
    indices s ∈ selections k (List.range m) := by
  induction k with
  | zero => simp [indices,selections]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨s 0, List.mem_range.mpr (s 0).isLt,List.mem_map.mpr ⟨indices (Fin.tail s),ih (Fin.tail s),?_⟩⟩
    simp [indices,List.ofFn_succ,Fin.tail]

theorem select_decode {m k : ℕ} {r : List ℕ} (h : r ∈ selections k (List.range m)) :
    ∃ s : Fin k → Fin m, r=indices s := by
  induction k generalizing r with
  | zero =>
    have := List.mem_singleton.mp h
    exact ⟨Fin.elim0,by simpa [indices] using this⟩
  | succ k ih =>
    obtain ⟨i,hr,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,rfl⟩ := ih hw
    refine ⟨Fin.cons ⟨i,List.mem_range.mp hr⟩ s,?_⟩
    simp [indices,List.ofFn_succ]

theorem accepted_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (y : Vec d) :
    accepted d (pack A) (List.ofFn b) (List.ofFn y) = true ↔ A *ᵥ y ≤ b := by
  simp only [accepted,pack,List.length_ofFn,List.isEmpty_iff,List.filter_eq_nil_iff,List.mem_range,
    decide_eq_true_eq, not_lt]
  constructor
  · intro h i
    have e := h i i.isLt
    change (∑ j, A i j * y j) ≤ b i
    simpa [entries,vec] using e
  · intro h i hi
    have e := h ⟨i,hi⟩
    change (∑ j, A ⟨i,hi⟩ j * y j) ≤ b ⟨i,hi⟩ at e
    simpa [entries,vec,hi] using e

theorem listed_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (y : List ℚ) :
    y ∈ enumerate d (pack A) (List.ofFn b) ↔ ∃ z ∈ vertices A b, List.ofFn z=y := by
  constructor
  · intro h
    obtain ⟨map,ok⟩ := List.mem_filter.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp map
    simp only [pack,List.length_ofFn] at hr
    obtain ⟨s,rfl⟩ := select_decode hr
    rw [candidate_correct] at ok ⊢
    have fs := (accepted_iff A b _).mp ok
    refine ⟨cramerPoint A b s,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,all_rows s,rfl⟩,?_⟩,rfl⟩
    apply decide_eq_true; exact fs
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨map,ok⟩ := List.mem_filter.mp hz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp map
    have f : ∀ i, A i ⬝ᵥ cramerPoint A b s ≤ b i := of_decide_eq_true ok
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨indices s,?_,candidate_correct _ _ _⟩,(accepted_iff A b _).mpr f⟩
    simpa [pack] using select_present s

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

variable {α β : Type} [Coding α] [Coding β]

def lists (k : ℕ) (l : List β) : List (List β) :=
  match k with
  | 0 => [[]]
  | k+1 => l.flatMap fun v => (lists k l).map (fun vs => v::vs)

theorem listsP [Inhabited β] (k : ℕ) : Automatic.Poly (lists (β := β) k) := by
  induction k with
  | zero => exact Automatic.Poly.const _
  | succ k ih =>
    change Automatic.Poly (fun l : List β => l.flatMap fun i => (lists k l).map (fun rest => i::rest))
    apply Automatic.Poly.list_flatMap _ Automatic.Poly.identity
    apply Automatic.Poly.list_map _ (Automatic.Poly.comp ih Automatic.Poly.fst)
    exact Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)

theorem mem_lists (k : ℕ) (l vs : List β) :
    vs ∈ lists k l ↔ vs.length = k ∧ ∀ v ∈ vs, v ∈ l := by
  induction k generalizing vs with
  | zero => cases vs <;> simp [lists]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      obtain ⟨len,sub⟩ := (ih w).mp hw
      exact ⟨by simp [len],fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hv) (sub z)⟩
    · rintro ⟨len,all⟩
      cases vs with
      | nil => simp at len
      | cons v vs =>
        exact List.mem_flatMap.mpr ⟨v,all _ List.mem_cons_self,List.mem_map.mpr
          ⟨vs,(ih _).mpr ⟨by simpa using len, fun z hz => all _ (List.mem_cons_of_mem _ hz)⟩,rfl⟩⟩

def someList (d : ℕ) (V : Rows) (test : Fin (d+2) → Rows → Bool) : Bool :=
  !(List.filter id (List.ofFn fun k : Fin (d+2) => !((lists k V).filter (test k)).isEmpty)).isEmpty

theorem someListP [Inhabited α] (d : ℕ) {V : α → Rows} {test : Fin (d+2) → α → Rows → Bool}
    (hV : Automatic.Poly V) (hT : ∀ k, Automatic.Poly (fun p : α × Rows => test k p.1 p.2)) :
    Automatic.Poly (fun x => someList d (V x) (fun k => test k x)) := by
  unfold someList
  apply Automatic.Poly.comp Automatic.Poly.bool_not
  apply Automatic.Poly.comp Automatic.Poly.list_empty
  apply Automatic.Poly.list_filter Automatic.Poly.snd
  apply tupleP
  intro k
  apply Automatic.Poly.comp Automatic.Poly.bool_not
  apply Automatic.Poly.comp Automatic.Poly.list_empty
  exact Automatic.Poly.list_filter (hT k) (Automatic.Poly.comp (listsP (β := List ℚ) k) hV)

theorem someList_iff (d : ℕ) (V : Rows) (test : Fin (d+2) → Rows → Bool) :
    someList d V test = true ↔
      ∃ (k : Fin (d+2)) (v : Rows), v.length=k ∧ (∀ z ∈ v,z ∈ V) ∧ test k v=true := by
  classical
  have existsPass {γ : Type} (l : List γ) (p : γ → Bool) :
      (!(l.filter p).isEmpty) = true ↔ ∃ x ∈ l, p x = true := by
    change Bool.not (l.filter p).isEmpty = true ↔ _
    have flip (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
    rw [flip,List.isEmpty_eq_false_iff_exists_mem]
    simp only [List.mem_filter]
  rw [someList,existsPass]
  constructor
  · rintro ⟨flag,hf,ok⟩
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
    obtain ⟨v,m,b⟩ := (existsPass _ _).mp ok
    exact ⟨k,v,((mem_lists _ _ _).mp m).1,((mem_lists _ _ _).mp m).2,b⟩
  · rintro ⟨k,v,len,sub,ok⟩
    refine ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩
    exact (existsPass _ _).mpr ⟨v,(mem_lists _ _ _).mpr ⟨len,sub⟩,ok⟩
end ConstrSOSP.Supplement.FixedStep.NativeVertex
end

-- SuppGeneralLP
section
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix ProjectionSize

private theorem append_iff {m n : ℕ} {U V : Type*} (a : Fin m → U) (b : Fin n → U)
    (r : Fin m → V) (s : Fin n → V) (P : U → V → Prop) :
    (∀ i, P (Fin.append a b i) (Fin.append r s i)) ↔ (∀ i, P (a i) (r i)) ∧ ∀ j, P (b j) (s j) := by
  rw [Fin.forall_fin_add]
  simp

def boxA {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) : Matrix (Fin (m+(d+d))) (Fin d) ℚ :=
  Fin.append (fun i => A i) (Fin.append (fun i => (1 : Matrix (Fin d) (Fin d) ℚ) i) (fun i => (-1 : Matrix (Fin d) (Fin d) ℚ) i))
def boxB {m : ℕ} (b : Vec m) (d C : ℕ) : Vec (m+(d+d)) :=
  Fin.append b (Fin.append (fun _ : Fin d => (C:ℚ)) (fun _ : Fin d => (C:ℚ)))

theorem box_spec {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (C : ℕ) (x : RVec d) :
    x ∈ Poly (fun i => coords (boxA A i)) (coords (boxB b d C)) ↔
      x ∈ Poly (fun i => coords (A i)) (coords b) ∧ (∀ i, |x i| ≤ C) := by
  change (∀ i, coords (boxA A i) ⬝ᵥ x ≤ (boxB b d C i:ℝ)) ↔ _
  unfold boxA boxB
  simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
  have ones (i : Fin d) : coords ((1:Matrix (Fin d) (Fin d) ℚ) i) = (1:Matrix (Fin d) (Fin d) ℝ) i := by
    ext j; simp [coords,one_apply]; split <;> simp_all
  have neg (i : Fin d) : coords ((-1:Matrix (Fin d) (Fin d) ℚ) i) = -((1:Matrix (Fin d) (Fin d) ℝ) i) := by
    ext j; simp [coords,one_apply]; split <;> simp_all
  have val (i : Fin d) : (1:Matrix (Fin d) (Fin d) ℝ) i ⬝ᵥ x = x i := congrFun (one_mulVec x) i
  simp only [ones,neg,neg_dotProduct,val,Rat.cast_natCast]
  constructor
  · rintro ⟨f,u,v⟩; exact ⟨f,fun i => abs_le.mpr ⟨neg_le.mp (v i),u i⟩⟩
  · rintro ⟨f,h⟩; exact ⟨f,fun i => (abs_le.mp (h i)).2,fun i => neg_le.mpr (abs_le.mp (h i)).1⟩

theorem box_bounded {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (C : ℕ) :
    Bornology.IsBounded (Poly (fun i => coords (boxA A i)) (coords (boxB b d C))) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(C:ℝ),fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  exact fun i => (box_spec A b C x).mp hx |>.2 i

private theorem qfeas_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (x : Vec d) :
    A *ᵥ x ≤ b ↔ coords x ∈ Poly (fun i => coords (A i)) (coords b) := by
  constructor <;> intro h i
  · change coords (A i) ⬝ᵥ coords x ≤ (b i:ℝ); rw [← cast_dot]; exact_mod_cast h i
  · have hi := h i; change coords (A i) ⬝ᵥ coords x ≤ (b i:ℝ) at hi; rw [←cast_dot] at hi; exact_mod_cast hi

theorem abs_height {B : ℕ} {q : ℚ} (h : heightOK B q) : |(q:ℝ)| ≤ B := by
  have hn : |(q.num:ℝ)| ≤ B := by
    have hi : (q.num.natAbs:ℤ) ≤ (B:ℤ) := by exact_mod_cast h.1
    rw [Int.natCast_natAbs] at hi
    exact_mod_cast hi
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have pos : (0:ℝ)<q.den := by positivity
  rw [← Rat.num_div_den q]
  push_cast
  rw [abs_div,abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (hn.trans (by nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg B : (0:ℝ)≤B)]))

def LP {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (B : ℕ) : Option (Vec d) :=
  boundedLP (boxA A) (boxB b d (sizeBound d B))

theorem LP_sound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (B : ℕ)
    (x : Vec d) (hx : LP A b B = some x) : A *ᵥ x ≤ b := by
  have h := boundedLP_sound _ _ _ hx
  exact (qfeas_iff A b x).mpr (((box_spec _ _ _ _).mp ((qfeas_iff _ _ x).mp h)).1)

theorem LP_complete {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i j,heightOK B (A i j)) (hb : ∀ i,heightOK B (b i))
    (feas : ∃ x, A *ᵥ x ≤ b) : (LP A b B).isSome := by
  obtain ⟨x,hx,sizes⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℚ) A b hB hA hb (by simpa using feas)
  apply boundedLP_complete _ _ _ (box_bounded A b (sizeBound d B))
  refine ⟨coords x,(box_spec A b _ _).mpr ⟨(qfeas_iff _ _ _).mp hx,?_⟩⟩
  intro i
  apply abs_height
  simpa [sizeBound] using sizes i

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppNativeGram
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
variable {A : Type} [Coding A]

abbrev Mat := List (List ℤ)
noncomputable def det : Mat → ℤ := Classical.choose InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant
@[fun_prop] theorem detP : OAI.MetricKMedian.Binary.Automatic.Poly det := (Classical.choose_spec InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant).1
theorem det_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : det (List.ofFn fun i => List.ofFn (M i)) = M.det :=
  (Classical.choose_spec InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant).2 n M

@[fun_prop] theorem addP {f g : A → ℤ} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => f a + g a) := OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intAdd) (OAI.MetricKMedian.Binary.Automatic.Poly.pair hf hg)
@[fun_prop] theorem subP {f g : A → ℤ} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => f a - g a) := OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intSub) (OAI.MetricKMedian.Binary.Automatic.Poly.pair hf hg)
@[fun_prop] theorem mulP {f g : A → ℤ} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => f a * g a) := OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intMul) (OAI.MetricKMedian.Binary.Automatic.Poly.pair hf hg)
@[fun_prop] theorem castP {f : A → ℕ} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) : OAI.MetricKMedian.Binary.Automatic.Poly (fun a => (f a : ℤ)) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intOfNat) hf
@[fun_prop] theorem sumP : OAI.MetricKMedian.Binary.Automatic.Poly (List.sum : List ℤ → ℤ) := by
  have hmap : OAI.MetricKMedian.Binary.Automatic.Poly (fun l : List ℤ => l.map (fun z : ℤ => (z:ℚ))) := OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (_ : List ℤ) (z : ℤ) => (z : ℚ)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.rat_ofInt OAI.MetricKMedian.Binary.Automatic.Poly.snd) OAI.MetricKMedian.Binary.Automatic.Poly.identity
  let h := (hmap.program.comp PolyProgram.ratSum).comp PolyProgram.ratNum
  refine ⟨h.congr _ ?_⟩
  intro l
  change ((l.map (fun z : ℤ => (z:ℚ))).sum).num = l.sum
  rw [← Int.cast_list_sum, Rat.num_intCast]
@[fun_prop] theorem prodP : OAI.MetricKMedian.Binary.Automatic.Poly (List.prod : List ℤ → ℤ) := by
  have hmap : OAI.MetricKMedian.Binary.Automatic.Poly (fun l : List ℤ => l.map (fun z : ℤ => (z:ℚ))) := OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun (_ : List ℤ) (z : ℤ) => (z : ℚ)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.rat_ofInt OAI.MetricKMedian.Binary.Automatic.Poly.snd) OAI.MetricKMedian.Binary.Automatic.Poly.identity
  let h := (hmap.program.comp PolyProgram.ratProd).comp PolyProgram.ratNum
  refine ⟨h.congr _ ?_⟩
  intro l
  change ((l.map (fun z : ℤ => (z:ℚ))).prod).num = l.prod
  rw [← Int.cast_list_prod, Rat.num_intCast]

def entry (m : Mat) (i j : ℕ) := ((m[i]?.getD [])[j]?).getD 0
@[fun_prop] theorem entryP {m : A → Mat} {i j : A → ℕ} (hm : OAI.MetricKMedian.Binary.Automatic.Poly m) (hi : OAI.MetricKMedian.Binary.Automatic.Poly i) (hj : OAI.MetricKMedian.Binary.Automatic.Poly j) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => entry (m a) (i a) (j a)) := OAI.MetricKMedian.Binary.Automatic.Poly.list_getD_comp 0 (OAI.MetricKMedian.Binary.Automatic.Poly.list_getD_comp [] hm hi) hj

def table (rows cols : List ℕ) (f : ℕ → ℕ → ℤ) : Mat :=
  rows.map fun i => cols.map fun j => f i j
theorem tableP {rows cols : A → List ℕ} {f : A → ℕ → ℕ → ℤ} (hr : OAI.MetricKMedian.Binary.Automatic.Poly rows) (hc : OAI.MetricKMedian.Binary.Automatic.Poly cols)
    (hf : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : (A × ℕ) × ℕ => f x.1.1 x.1.2 x.2)) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => table (rows a) (cols a) (f a)) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.list_map (OAI.MetricKMedian.Binary.Automatic.Poly.list_map hf (OAI.MetricKMedian.Binary.Automatic.Poly.comp hc OAI.MetricKMedian.Binary.Automatic.Poly.fst)) hr

def partialPower (ns : List ℕ) (base : ℤ) (j : ℕ) : ℤ :=
  ((ns.filter (fun k => decide (k < j))).map (fun _ => base)).prod
@[fun_prop] theorem powerP [Inhabited A] {ns : A → List ℕ} {base : A → ℤ} {j : A → ℕ}
    (hn : OAI.MetricKMedian.Binary.Automatic.Poly ns) (hb : OAI.MetricKMedian.Binary.Automatic.Poly base) (hj : OAI.MetricKMedian.Binary.Automatic.Poly j) : OAI.MetricKMedian.Binary.Automatic.Poly (fun a => partialPower (ns a) (base a) (j a)) := by
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp prodP (OAI.MetricKMedian.Binary.Automatic.Poly.list_map (OAI.MetricKMedian.Binary.Automatic.Poly.comp hb OAI.MetricKMedian.Binary.Automatic.Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.list_filter (OAI.MetricKMedian.Binary.Automatic.Poly.nat_lt_comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp hj OAI.MetricKMedian.Binary.Automatic.Poly.fst)) hn))

private theorem filter_range (n j : ℕ) :
    (List.range n).filter (fun k => decide (k < j)) = List.range (min n j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < j
    · simp [h, Nat.min_eq_left h.le, List.range_succ]
    · simp [h, Nat.min_eq_right (by omega : j ≤ n), Nat.min_eq_right (by omega : j ≤ n+1)]
theorem partialPower_range (n j : ℕ) (x : ℤ) (hj : j ≤ n) : partialPower (List.range n) x j = x^j := by
  simp [partialPower, filter_range, Nat.min_eq_right hj]

def cramerTable (samples : List ℤ) (j : ℕ) : Mat :=
  let ns := List.range samples.length
  table ns ns fun i k => if k = j then samples[i]?.getD 0 else partialPower ns (i : ℤ) k
@[fun_prop] theorem cramerTableP : OAI.MetricKMedian.Binary.Automatic.Poly (fun x : List ℤ × ℕ => cramerTable x.1 x.2) := by
  unfold cramerTable
  apply tableP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.fst)
  apply OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop
  · fun_prop
  · fun_prop
  · apply powerP
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun l : List ℤ => List.range l.length) OAI.MetricKMedian.Binary.Automatic.Poly.list_indices (by fun_prop)
    · fun_prop
    · fun_prop
noncomputable def coefficients (samples : List ℤ) : List ℤ :=
  (List.range samples.length).map fun j => det (cramerTable samples j)
@[fun_prop] theorem coefficientsP : OAI.MetricKMedian.Binary.Automatic.Poly coefficients := by
  exact OAI.MetricKMedian.Binary.Automatic.Poly.list_map (OAI.MetricKMedian.Binary.Automatic.Poly.comp detP cramerTableP) OAI.MetricKMedian.Binary.Automatic.Poly.list_indices

end ConstrSOSP.Supplement.NativeGram
end

-- SuppNativePencil
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
variable {A : Type} [Coding A]
def pack {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Mat := List.ofFn fun i => List.ofFn (M i)

theorem range_map {T : Type} (n : ℕ) (f : ℕ → T) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp
theorem table_rows (n : ℕ) (f : ℕ → ℕ → ℤ) :
    table (List.range n) (List.range n) f = pack (fun i j : Fin n => f i j) := by
  simp only [table,range_map,pack]
theorem entry_pack {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : entry (pack M) i j = M i j := by
  simp [entry, pack, i.isLt, j.isLt]

def vand (n : ℕ) := Matrix.vandermonde (fun i : Fin n => (i.val : ℤ))
theorem vand_ne_zero (n : ℕ) : (vand n).det ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro a b h
  exact Fin.ext (Int.ofNat_inj.mp h)

private theorem cramerRows {n : ℕ} (values : Fin n → ℤ) (j : Fin n) :
    cramerTable (List.ofFn values) j = pack ((vand n).updateCol j values) := by
  simp only [cramerTable, List.length_ofFn, table_rows]
  congr 1
  ext i k
  rw [Matrix.updateCol_apply]
  by_cases h : k = j
  · subst k; simp [i.isLt]
  · have hn : k.val ≠ j.val := fun eq => h (Fin.ext eq)
    simp [h, hn, vand, Matrix.vandermonde_apply, partialPower_range n k.val _ k.isLt.le]

theorem scaled_coefficient_table {n : ℕ} (c : Fin n → ℤ) :
    coefficients (List.ofFn fun i : Fin n => ∑ j : Fin n, c j * (i.val : ℤ)^j.val) =
    List.ofFn (fun j => (vand n).det * c j) := by
  simp only [coefficients,List.length_ofFn,range_map]
  congr 1
  funext j
  rw [cramerRows,pack,det_rows]
  change ((vand n).updateCol j (fun i => ∑ k, c k • (vand n) i k)).det = _
  rw [Matrix.det_updateCol_sum]
  exact mul_comm _ _

def nodeList (m : Mat) : List ℕ := List.range (m.length+1)
@[fun_prop] theorem nodeP : OAI.MetricKMedian.Binary.Automatic.Poly nodeList := by
  have h : OAI.MetricKMedian.Binary.Automatic.Poly (fun m : Mat => ([] : List ℤ) :: m) := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : List ℤ × Mat => p.1 :: p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_cons (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const ([] : List ℤ)) OAI.MetricKMedian.Binary.Automatic.Poly.identity)
  unfold nodeList
  simpa only [List.length_cons] using (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : Mat => List.range x.length) OAI.MetricKMedian.Binary.Automatic.Poly.list_indices h)

def shifted (m : Mat) (t i j : ℕ) : ℤ := (if i = j then (t:ℤ) else 0) - entry m i j
@[fun_prop] theorem shiftedP {m : A → Mat} {t i j : A → ℕ} (hm : OAI.MetricKMedian.Binary.Automatic.Poly m) (ht : OAI.MetricKMedian.Binary.Automatic.Poly t) (hi : OAI.MetricKMedian.Binary.Automatic.Poly i) (hj : OAI.MetricKMedian.Binary.Automatic.Poly j) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => shifted (m a) (t a) (i a) (j a)) := by
  exact subP (OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop (OAI.MetricKMedian.Binary.Automatic.Poly.nat_eq_comp hi hj) (castP ht) (Automatic.Poly.const (0 : ℤ))) (entryP hm hi hj)

def pencil (m : Mat) (t : ℕ) : Mat := table (List.range m.length) (List.range m.length) (shifted m t)
@[fun_prop] theorem pencilP {m : A → Mat} {t : A → ℕ} (hm : OAI.MetricKMedian.Binary.Automatic.Poly m) (ht : OAI.MetricKMedian.Binary.Automatic.Poly t) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => pencil (m a) (t a)) := by
  apply tableP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices hm) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices hm)
  apply shiftedP (OAI.MetricKMedian.Binary.Automatic.Poly.comp hm (by fun_prop)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp ht (by fun_prop)) (by fun_prop) (by fun_prop)

def adjPencil (m : Mat) (t i j : ℕ) : Mat :=
  table (List.range m.length) (List.range m.length) fun r c =>
    if r = j then (if c = i then 1 else 0) else shifted m t r c
@[fun_prop] theorem adjPencilP {m : A → Mat} {t i j : A → ℕ} (hm : OAI.MetricKMedian.Binary.Automatic.Poly m) (ht : OAI.MetricKMedian.Binary.Automatic.Poly t) (hi : OAI.MetricKMedian.Binary.Automatic.Poly i) (hj : OAI.MetricKMedian.Binary.Automatic.Poly j) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => adjPencil (m a) (t a) (i a) (j a)) := by
  apply tableP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices hm) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.list_indices hm)
  apply OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop (OAI.MetricKMedian.Binary.Automatic.Poly.nat_eq_comp (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.comp hj (by fun_prop)))
  · exact OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop (OAI.MetricKMedian.Binary.Automatic.Poly.nat_eq_comp (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.comp hi (by fun_prop))) (Automatic.Poly.const (1 : ℤ)) (Automatic.Poly.const (0 : ℤ))
  · exact shiftedP (OAI.MetricKMedian.Binary.Automatic.Poly.comp hm (by fun_prop)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp ht (by fun_prop)) (by fun_prop) (by fun_prop)

noncomputable def charCoeffs (m : Mat) : List ℤ := coefficients ((nodeList m).map fun t => det (pencil m t))
@[fun_prop] theorem charCoeffsP : OAI.MetricKMedian.Binary.Automatic.Poly charCoeffs :=
  by
  unfold charCoeffs
  apply OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=coefficients) coefficientsP
  exact OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f:=fun m t => det (pencil m t)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp detP (pencilP OAI.MetricKMedian.Binary.Automatic.Poly.fst OAI.MetricKMedian.Binary.Automatic.Poly.snd)) nodeP

noncomputable def adjCoeffs (m : Mat) (i j : ℕ) : List ℤ := coefficients ((nodeList m).map fun t => det (adjPencil m t i j))
@[fun_prop] theorem adjCoeffsP {m : A → Mat} {i j : A → ℕ} (hm : OAI.MetricKMedian.Binary.Automatic.Poly m) (hi : OAI.MetricKMedian.Binary.Automatic.Poly i) (hj : OAI.MetricKMedian.Binary.Automatic.Poly j) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => adjCoeffs (m a) (i a) (j a)) :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp coefficientsP (OAI.MetricKMedian.Binary.Automatic.Poly.list_map (OAI.MetricKMedian.Binary.Automatic.Poly.comp detP (adjPencilP (OAI.MetricKMedian.Binary.Automatic.Poly.comp hm OAI.MetricKMedian.Binary.Automatic.Poly.fst) OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp hi OAI.MetricKMedian.Binary.Automatic.Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.comp hj OAI.MetricKMedian.Binary.Automatic.Poly.fst))) (OAI.MetricKMedian.Binary.Automatic.Poly.comp nodeP hm))

end ConstrSOSP.Supplement.NativeGram
end

-- SuppNativeMatOps
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
variable {A : Type} [Coding A]
def sandwich (m h : Mat) : Mat :=
  let ns := List.range m.length
  table ns ns fun i j => (ns.map (fun k =>
    entry m k i * (ns.map fun l => entry h k l * entry m l j).sum)).sum
@[fun_prop] theorem sandwichP : OAI.MetricKMedian.Binary.Automatic.Poly (fun p : Mat × Mat => sandwich p.1 p.2) := by
  unfold sandwich
  have idx : OAI.MetricKMedian.Binary.Automatic.Poly (fun m : Mat => List.range m.length) := OAI.MetricKMedian.Binary.Automatic.Poly.list_indices
  apply tableP (OAI.MetricKMedian.Binary.Automatic.Poly.comp idx OAI.MetricKMedian.Binary.Automatic.Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.comp idx OAI.MetricKMedian.Binary.Automatic.Poly.fst)
  apply OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=List.sum) sumP
  apply OAI.MetricKMedian.Binary.Automatic.Poly.list_map _ (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun m : Mat => List.range m.length) idx (by fun_prop))
  apply mulP
  · apply entryP <;> fun_prop
  · apply OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=List.sum) sumP
    apply OAI.MetricKMedian.Binary.Automatic.Poly.list_map _ (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun m : Mat => List.range m.length) idx (by fun_prop))
    apply mulP <;> (apply entryP <;> fun_prop)

theorem sandwich_pack {n : ℕ} (P H : Matrix (Fin n) (Fin n) ℤ) :
    sandwich (pack P) (pack H) = pack (P.transpose * (H * P)) := by
  unfold sandwich
  rw [show (pack P).length = n by simp [pack],table_rows]
  congr 1
  ext i j
  simp only [range_map, List.sum_ofFn, entry_pack, Matrix.mul_apply,Matrix.transpose_apply]

def gram (dim : List Unit) (b : Mat) : Mat :=
  let ds := List.range dim.length
  table ds ds fun i j => ((List.range b.length).map fun k => entry b k i * entry b k j).sum
@[fun_prop] theorem gramP : OAI.MetricKMedian.Binary.Automatic.Poly (fun p : List Unit × Mat => gram p.1 p.2) := by
  unfold gram
  apply tableP (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun l : List Unit => List.range l.length) OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.fst)
    (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun l : List Unit => List.range l.length) OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.fst)
  apply OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=List.sum) sumP
  apply OAI.MetricKMedian.Binary.Automatic.Poly.list_map _ (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun m : Mat => List.range m.length) OAI.MetricKMedian.Binary.Automatic.Poly.list_indices (by fun_prop))
  apply mulP <;> (apply entryP <;> fun_prop)

def rows {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) : Mat := List.ofFn fun i => List.ofFn (B i)
theorem entry_rows {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (j : Fin n) :
    entry (rows B) i j = B i j := by simp [rows,entry,i.isLt,j.isLt]

theorem gram_rows {r n : ℕ} (b : Matrix (Fin r) (Fin n) ℤ) (dim : List Unit) (hd : dim.length = n) :
    gram dim (rows b) = pack (b.transpose * b) := by
  unfold gram
  rw [hd, show (rows b).length = r by simp [rows], table_rows]
  congr 1
  ext i j
  simp only [range_map,List.sum_ofFn,entry_rows,Matrix.mul_apply,Matrix.transpose_apply]

end ConstrSOSP.Supplement.NativeGram
end

-- SuppQuadraticChecker
section
namespace ConstrSOSP.Supplement

private theorem normE {d : ℕ} (v : Fin d → ℝ) :
    ApproxVI.euclNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  simp [ApproxVI.euclNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs]

private theorem sq_norm {d : ℕ} (v : Fin d → ℝ) :
    ApproxVI.euclNorm v^2 = ∑ i, v i^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem op_norm_le_iff_quadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {L : ℝ} (hL : 0 ≤ L) :
    HighDimProb.QuadraticForms.opNorm A ≤ L ↔
      ∀ y : Fin d → ℝ, (∑ i, (A.mulVec y i)^2) ≤ L^2 * ∑ i, (y i)^2 := by
  let F := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A
  change ‖F‖ ≤ L ↔ _
  constructor
  · intro hf y
    have h := (F.le_opNorm (WithLp.toLp 2 y)).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    change ‖WithLp.toLp 2 (A.mulVec y)‖ ≤ L*‖WithLp.toLp 2 y‖ at h
    rw [← normE, ← normE] at h
    have hq := pow_le_pow_left₀ (show 0 ≤ ApproxVI.euclNorm (A.mulVec y) from Real.sqrt_nonneg _) h 2
    simpa only [mul_pow, sq_norm] using hq
  · intro h
    apply F.opNorm_le_bound hL
    intro y
    let v := WithLp.ofLp y
    change ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ L*‖WithLp.toLp 2 v‖
    rw [← normE,← normE]
    have hn : 0 ≤ L*ApproxVI.euclNorm v := mul_nonneg hL (Real.sqrt_nonneg _)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hn
    simpa only [mul_pow, sq_norm] using h v

theorem active_curvature_iff_quadratic {m d : ℕ} (A : Fin m → Fin d → ℝ) (B : Fin m → ℝ)
    (x : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (∀ y : Fin d → ℝ, (∀ j, A j ⬝ᵥ x = B j → A j ⬝ᵥ y = 0) →
      ApproxVI.euclNorm y = 1 → -ε ≤ y ⬝ᵥ H.mulVec y) ↔
    (∀ y : Fin d → ℝ, (∀ j, A j ⬝ᵥ x = B j → A j ⬝ᵥ y = 0) →
      -ε * (∑ i, y i^2) ≤ y ⬝ᵥ H.mulVec y) := by
  constructor
  · intro h y hy
    let n := ApproxVI.euclNorm y
    by_cases hn : n = 0
    · have he : y=0 := by
        change ApproxVI.euclNorm y = 0 at hn
        rw [normE] at hn
        have hh := norm_eq_zero.mp hn
        exact congrArg WithLp.ofLp hh
      simp [he]
    · have hp : 0 < n := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
      have hu : ApproxVI.euclNorm (n⁻¹ • y) = 1 := by
        change ApproxVI.euclNorm (n⁻¹ • y) = 1
        rw [normE, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
          ← normE]
        exact inv_mul_cancel₀ hn
      have ha := h (n⁻¹ • y) (fun j hj => by simp [dotProduct_smul, hy j hj]) hu
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at ha
      rw [← sq_norm]
      change -ε * n^2 ≤ _
      field_simp [hn] at ha
      nlinarith
  · intro h y hy hn
    have hs : (∑ i, y i^2) = 1 := by rw [← sq_norm, hn]; norm_num
    simpa [hs] using h y hy

end ConstrSOSP.Supplement
end

-- ActiveKernel
section
namespace ConstrSOSP.Supplement.ActiveKernel
open Matrix
variable {d : ℕ} {R : Type} [Field R] [DecidableEq R]
abbrev V (R : Type) (d : ℕ) := Fin d → R
abbrev M (R : Type) (d : ℕ) := Matrix (Fin d) (Fin d) R

def pivots (a : V R d) (P : M R d) : Finset (Fin d) :=
  Finset.univ.filter fun j => (a ᵥ* P) j ≠ 0

def tighten (a : V R d) (P : M R d) : M R d :=
  if h : (pivots a P).Nonempty then
    let j := (pivots a P).min' h
    let z := a ᵥ* P
    P - (z j)⁻¹ • vecMulVec (Pᵀ j) z
  else P

private theorem pivot_effect (a : V R d) (P : M R d) (j : Fin d) (v : V R d) :
    (P - ((a ᵥ* P) j)⁻¹ • vecMulVec (Pᵀ j) (a ᵥ* P)).mulVec v =
    P.mulVec v - ((a ⬝ᵥ P.mulVec v)/((a ᵥ* P) j)) • Pᵀ j := by
  rw [sub_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_mulVec]
  ext i
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem kills (a : V R d) (P : M R d) (v : V R d) :
    a ⬝ᵥ (tighten a P).mulVec v = 0 := by
  classical
  unfold tighten
  split
  · rename_i h
    let j := (pivots a P).min' h
    have nz : (a ᵥ* P) j ≠ 0 := (Finset.mem_filter.mp ((pivots a P).min'_mem h)).2
    rw [pivot_effect,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    change _ - (a ⬝ᵥ P.mulVec v / (a ᵥ* P) j) * (a ᵥ* P) j = _
    field_simp <;> ring
  · rename_i he
    have hz : a ᵥ* P = 0 := by
      ext j
      by_contra hn
      exact he ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    simp [dotProduct_mulVec,hz]

theorem preserves (a b : V R d) (P : M R d) (h : ∀ x, b ⬝ᵥ P.mulVec x=0) (v : V R d) :
    b ⬝ᵥ (tighten a P).mulVec v = 0 := by
  unfold tighten
  split
  · rename_i hh
    let j := (pivots a P).min' hh
    have hj := h (Pi.single j 1)
    have col : P.mulVec (Pi.single j 1) = Pᵀ j := by ext i; simp [Matrix.mulVec, dotProduct,Pi.single_apply]
    rw [col] at hj
    rw [pivot_effect,dotProduct_sub,dotProduct_smul,h,hj,smul_zero,sub_zero]
  · exact h v

theorem fixes (a : V R d) (P : M R d) (v : V R d) (hP : P.mulVec v = v) (ha : a ⬝ᵥ v = 0) :
    (tighten a P).mulVec v = v := by
  unfold tighten
  split
  · rw [pivot_effect,hP,ha,zero_div,zero_smul,sub_zero]
  · exact hP

def kernel : List (V R d) → M R d
  | [] => 1
  | a::rows => tighten a (kernel rows)

theorem range_kernel (rows : List (V R d)) (v : V R d) :
    (∀ a ∈ rows, a ⬝ᵥ (kernel rows).mulVec v = 0) ∧
    ((∀ a ∈ rows, a ⬝ᵥ v = 0) → (kernel rows).mulVec v = v) := by
  induction rows generalizing v with
  | nil => simp [kernel]
  | cons a rows ih =>
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact kills b _ v
      · exact preserves a b _ (fun x => (ih x).1 b h) v
    · intro h
      exact fixes a _ v ((ih v).2 (fun b hb => h b (List.mem_cons_of_mem _ hb))) (h a (by simp))

end ConstrSOSP.Supplement.ActiveKernel
end

-- ActiveKernelTest
section
namespace ConstrSOSP.Supplement.ActiveKernel
open Matrix
variable {d : ℕ}

private theorem map_tighten {R S : Type} [Field R] [Field S] [DecidableEq R] [DecidableEq S]
    (f : R →+* S) (a : V R d) (P : M R d) :
    (tighten a P).map f = tighten (f ∘ a) (P.map f) := by
  have ps : pivots (f ∘ a) (P.map f) = pivots a P := by
    ext j
    simp only [pivots,Finset.mem_filter,Finset.mem_univ,true_and,← f.map_vecMul]
    exact (not_congr (map_eq_zero f))
  unfold tighten
  simp only [ps]
  split
  · ext i j
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,transpose_apply,
      map_sub,map_mul,map_inv₀,← f.map_vecMul]
    all_goals rfl
  · rfl

theorem map_kernel {R S : Type} [Field R] [Field S] [DecidableEq R] [DecidableEq S] (f : R →+* S)
    (rows : List (V R d)) : (kernel rows).map f = kernel (rows.map (fun a => f ∘ a)) := by
  induction rows with
  | nil => ext i j; by_cases h : i=j <;> simp [kernel,Matrix.one_apply,h]
  | cons a rows ih => simpa only [List.map_cons,kernel,map_tighten,ih]

def feature {R : Type} [CommRing R] (P H : M R d) (eps : R) := Pᵀ * (H + Hᵀ + (2*eps) • (1 : M R d)) * P

theorem feature_q (P H : M ℝ d) (eps : ℝ) (x : V ℝ d) :
    x ⬝ᵥ (feature P H eps).mulVec x =
     2*((P.mulVec x) ⬝ᵥ H.mulVec (P.mulVec x) + eps * ∑ i, (P.mulVec x i)^2) := by
  simp only [feature,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm (P.mulVec x),
    add_mulVec,smul_mulVec,one_mulVec,add_dotProduct,smul_dotProduct,smul_eq_mul]
  have same := dotProduct_transpose_mulVec H (P.mulVec x) (P.mulVec x)
  have sq (y : V ℝ d) : y ⬝ᵥ y = ∑ i, (y i)^2 := by simp [dotProduct,pow_two]
  rw [show Hᵀ.mulVec (P.mulVec x) ⬝ᵥ P.mulVec x = P.mulVec x ⬝ᵥ H.mulVec (P.mulVec x) by rwa [dotProduct_comm]]
  rw [sq,dotProduct_comm (H.mulVec (P.mulVec x))]
  ring

theorem feature_test (rows : List (V ℝ d)) (H : M ℝ d) (eps : ℝ) :
    (∀ y, (∀ a ∈ rows, a ⬝ᵥ y = 0) → -eps * ∑ i, (y i)^2 ≤ y ⬝ᵥ H.mulVec y) ↔
      ∀ x, 0 ≤ x ⬝ᵥ (feature (kernel rows) H eps).mulVec x := by
  constructor
  · intro good x
    rw [feature_q]
    have h := good _ (range_kernel rows x).1
    linarith
  · intro pos y hy
    have h := pos y
    rw [feature_q,(range_kernel rows y).2 hy] at h
    linarith
end ConstrSOSP.Supplement.ActiveKernel
end

-- IntPSD
section
namespace ConstrSOSP.Supplement.ActiveKernel
open Matrix
variable {d : ℕ}

def common {I : Type} [Fintype I] (r : I → ℚ) : ℕ := ∏ i, (r i).den
def integerize {I : Type} [Fintype I] (r : I → ℚ) (i : I) : ℤ :=
  (r i).num * (common r / (r i).den : ℕ)

theorem common_pos {I : Type} [Fintype I] (r : I → ℚ) : 0 < common r :=
  Finset.prod_pos fun i _ => (r i).den_pos

theorem integerize_eq {I : Type} [Fintype I] (r : I → ℚ) (i : I) :
    (integerize r i:ℚ) = (common r:ℚ)*r i := by
  have hd : (r i).den ∣ common r := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  have mul := Nat.div_mul_cancel hd
  have num := (eq_div_iff (show ((r i).den:ℚ)≠0 by exact_mod_cast (r i).den_ne_zero)).mp (Rat.num_div_den (r i)).symm
  have hm : ((common r / (r i).den : ℕ):ℚ) * ((r i).den:ℚ) = (common r:ℚ) := by exact_mod_cast mul
  rw [integerize,Int.cast_mul,Int.cast_natCast,← num,← hm]
  ring

def realMatrix (Z : M ℤ d) : M ℝ d := Z.map (Int.castRingHom ℝ)

private theorem qcast (Z : M ℤ d) (v : V ℤ d) : ((v ⬝ᵥ Z.mulVec v:ℤ):ℝ) =
    (fun i => (v i:ℝ)) ⬝ᵥ (realMatrix Z).mulVec (fun i => (v i:ℝ)) := by
  simp [dotProduct,Matrix.mulVec,realMatrix]

theorem psd_int (Z : M ℤ d) (sym : Z.IsSymm) :
    Z.PosSemidef ↔ ∀ v : V ℝ d, 0 ≤ v ⬝ᵥ (realMatrix Z).mulVec v := by
  constructor
  · intro hz v
    have dense : DenseRange (fun r : V ℚ d => fun i => (r i:ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
    refine dense.induction_on (p:=fun y => 0 ≤ y ⬝ᵥ (realMatrix Z).mulVec y) v ?_ ?_
    · apply isClosed_le continuous_const
      unfold dotProduct Matrix.mulVec; fun_prop
    · intro r
      have h1 := hz.dotProduct_mulVec_nonneg (integerize r)
      simp only [star_trivial] at h1
      have h2 : (0:ℝ) ≤ ((integerize r ⬝ᵥ Z.mulVec (integerize r):ℤ):ℝ) := by exact_mod_cast h1
      rw [qcast] at h2
      have scale : (fun i => (integerize r i:ℝ)) = (common r : ℝ) • (fun i => (r i:ℝ)) := by
        funext i
        change (integerize r i:ℝ)=(common r:ℝ)*(r i:ℝ)
        exact_mod_cast integerize_eq r i
      rw [scale,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h2
      have hp : (0:ℝ) < common r := by exact_mod_cast common_pos r
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h2 hp) hp
  · intro hz
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr sym)
    intro v
    have h := hz (fun i => (v i:ℝ))
    rw [← qcast] at h
    simp only [star_trivial]
    exact_mod_cast h

end ConstrSOSP.Supplement.ActiveKernel
end

-- RatCurvature
section
namespace ConstrSOSP.Supplement.ActiveKernel
open Matrix
variable {m d : ℕ}

def clear (Q : M ℚ d) : M ℤ d := Matrix.of fun i j => integerize (fun ij : Fin d × Fin d => Q ij.1 ij.2) (i,j)
def matrixScale (Q : M ℚ d) := common (fun ij : Fin d × Fin d => Q ij.1 ij.2)
noncomputable def toReal (Q : M ℚ d) : M ℝ d := Q.map (Rat.castHom ℝ)

theorem clear_ok (Q : M ℚ d) :
    realMatrix (clear Q) = (matrixScale Q:ℝ) • toReal Q := by
  ext i j
  change (integerize (fun ij : Fin d × Fin d => Q ij.1 ij.2) (i,j):ℝ) = (matrixScale Q:ℝ)*(Q i j:ℝ)
  exact_mod_cast integerize_eq (fun ij : Fin d × Fin d => Q ij.1 ij.2) (i,j)

private theorem symmetric_feature (P H : M ℚ d) (e : ℚ) : (feature P H e).IsSymm := by
  change (feature P H e)ᵀ = _
  simp only [feature,transpose_mul,transpose_transpose,transpose_add,transpose_smul,transpose_one]
  rw [add_comm Hᵀ H,Matrix.mul_assoc]

theorem rational_psd (Q : M ℚ d) (sym : Q.IsSymm) :
    (clear Q).PosSemidef ↔ ∀ y, 0 ≤ y ⬝ᵥ (toReal Q).mulVec y := by
  have cz := clear_ok Q
  have h : (clear Q).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    apply Int.cast_injective (α:=ℝ)
    have a := congrFun (congrFun cz i) j
    have b := congrFun (congrFun cz j) i
    change ((clear Q i j:ℤ):ℝ) = (matrixScale Q:ℝ)*(Q i j:ℝ) at a
    change ((clear Q j i:ℤ):ℝ) = (matrixScale Q:ℝ)*(Q j i:ℝ) at b
    simp only [sym.apply i j] at *
    congr 1
    exact symm (by simpa using a.trans b.symm)
  rw [psd_int _ h,cz]
  have pos : (0:ℝ) < matrixScale Q := by exact_mod_cast common_pos (fun ij : Fin d × Fin d => Q ij.1 ij.2)
  simp [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,pos]

def activeRows (A : Fin m → V ℚ d) (b : Fin m → ℚ) (x : V ℚ d) :=
  ((List.finRange m).filter fun j => decide (A j ⬝ᵥ x = b j)).map A
def testMatrix (A : Fin m → V ℚ d) (b : Fin m → ℚ) (x : V ℚ d) (H : M ℚ d) (eps : ℚ) :=
  clear (feature (kernel (activeRows A b x)) H eps)

theorem testMatrix_correct (A : Fin m → V ℚ d) (b : Fin m → ℚ) (x : V ℚ d) (H : M ℚ d) (eps : ℚ) :
    (testMatrix A b x H eps).PosSemidef ↔
    ∀ y : V ℝ d, (∀ j, (fun i => (A j i:ℝ)) ⬝ᵥ (fun i => (x i:ℝ)) = b j → (fun i => (A j i:ℝ)) ⬝ᵥ y = 0) →
      ApproxVI.euclNorm y = 1 → -(eps:ℝ) ≤ y ⬝ᵥ (toReal H).mulVec y := by
  let rows := activeRows A b x
  let cast : ℚ →+* ℝ := Rat.castHom ℝ
  let rr := rows.map (fun a => cast ∘ a)
  have hs (y : V ℝ d) : (∀ a ∈ rr, a ⬝ᵥ y = 0) ↔
      (∀ j, (fun i => (A j i:ℝ)) ⬝ᵥ (fun i => (x i:ℝ)) = b j → (fun i => (A j i:ℝ)) ⬝ᵥ y =0) := by
    simp only [rr,rows,activeRows,List.forall_mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    have eq (j : Fin m) : ((fun i => (A j i:ℝ)) ⬝ᵥ (fun i => (x i:ℝ)) = b j) ↔ A j ⬝ᵥ x = b j := by
      change ((cast ∘ A j) ⬝ᵥ (cast ∘ x) = cast (b j)) ↔ _
      rw [← cast.map_dotProduct (A j) x]
      exact cast.injective.eq_iff
    simp_rw [eq]
    rfl
  have fm : toReal (feature (kernel rows) H eps) = feature (kernel rr) (toReal H) (eps:ℝ) := by
    have ker := map_kernel cast rows
    change (feature (kernel rows) H eps).map cast = _
    rw [← ker]
    ext i j
    simp [feature,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,toReal,Matrix.one_apply,cast,apply_ite]
  rw [testMatrix,rational_psd _ (symmetric_feature _ _ _),fm,← feature_test]
  rw [active_curvature_iff_quadratic]
  simp_rw [hs]
end ConstrSOSP.Supplement.ActiveKernel
end

-- SuppNativeClear
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
variable {A : Type} [Coding A]

abbrev QMat := List (List ℚ)
def qrows {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℚ) : QMat := List.ofFn fun i => List.ofFn (B i)

@[fun_prop] theorem natProdP : Automatic.Poly (List.prod : List ℕ → ℕ) := by
  have castList : Automatic.Poly (fun xs : List ℕ => xs.map (fun x : ℕ => (x : ℤ))) :=
    Automatic.Poly.list_map (f:=fun (_ : List ℕ) (x : ℕ) => (x : ℤ)) (castP Automatic.Poly.snd) Automatic.Poly.identity
  let prog := (castList.program.comp prodP.program).comp PolyProgram.intAbs
  refine ⟨prog.congr _ ?_⟩
  intro xs
  change ((xs.map (fun x : ℕ => (x:ℤ))).prod).natAbs = xs.prod
  rw [← Nat.cast_list_prod, Int.natAbs_natCast]
def denominator (r : List ℚ) : ℕ := (r.map Rat.den).prod
@[fun_prop] theorem denP : Automatic.Poly denominator := by
  unfold denominator
  exact Automatic.Poly.comp (f:=List.prod) natProdP (Automatic.Poly.list_map (f:=fun (_ : List ℚ) (q : ℚ) => q.den) (Automatic.Poly.comp (f:=Rat.den) (Automatic.Poly.of_program PolyProgram.ratDen) Automatic.Poly.snd) Automatic.Poly.identity)
def totalDen (b : QMat) : ℕ := (b.map denominator).prod
@[fun_prop] theorem totalDenP : Automatic.Poly totalDen := by
  unfold totalDen
  apply Automatic.Poly.comp (f:=List.prod) natProdP
  exact Automatic.Poly.list_map (f:=fun (_ : QMat) r => denominator r) (Automatic.Poly.comp denP Automatic.Poly.snd) Automatic.Poly.identity
def scaled (D : ℕ) (q : ℚ) : ℤ := q.num * ((D / q.den : ℕ):ℤ)
@[fun_prop] theorem scaledP {D : A → ℕ} {q : A → ℚ} (hD : Automatic.Poly D) (hq : Automatic.Poly q) :
    Automatic.Poly (fun a => scaled (D a) (q a)) := by
  apply mulP (Automatic.Poly.comp (f:=Rat.num) (Automatic.Poly.of_program PolyProgram.ratNum) hq)
  apply castP
  exact Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1 / p.2) (Automatic.Poly.of_program PolyProgram.natDiv)
    (Automatic.Poly.pair hD (Automatic.Poly.comp (f:=Rat.den) (Automatic.Poly.of_program PolyProgram.ratDen) hq))
def clearMatrix (b : QMat) : Mat := b.map fun r => r.map fun q => scaled (totalDen b) q
@[fun_prop] theorem clearMatrixP : Automatic.Poly clearMatrix := by
  unfold clearMatrix
  apply Automatic.Poly.list_map _ Automatic.Poly.identity
  apply Automatic.Poly.list_map _ Automatic.Poly.snd
  apply scaledP (Automatic.Poly.comp totalDenP (by fun_prop)) Automatic.Poly.snd

theorem totalDen_rows {r n : ℕ} (b : Matrix (Fin r) (Fin n) ℚ) :
    totalDen (qrows b) = ActiveKernel.common (fun p : Fin r × Fin n => b p.1 p.2) := by
  simp only [totalDen,qrows,denominator,← List.ofFn_comp',List.prod_ofFn,ActiveKernel.common,Fintype.prod_prod_type]
theorem clearMatrix_rows {r n : ℕ} (b : Matrix (Fin r) (Fin n) ℚ) :
    clearMatrix (qrows b) = rows (fun i j => ActiveKernel.integerize (fun p : Fin r × Fin n => b p.1 p.2) (i,j)) := by
  unfold clearMatrix
  rw [totalDen_rows]
  simp only [qrows,rows,← List.ofFn_comp',scaled,ActiveKernel.integerize]

end ConstrSOSP.Supplement.NativeGram
end

-- SuppQPSolve
section
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix ProjectionSize

def height (r : ℚ) : ℕ := max r.num.natAbs r.den

def inputHeight {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) : ℕ :=
  max 1 (Finset.univ.sup (fun i => max (height (b i)) (Finset.univ.sup (fun j => height (A i j)))))

def solveLP {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) := LP A b (inputHeight A b)

theorem solveLP_complete {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (h : ∃ x, A *ᵥ x ≤ b) : (solveLP A b).isSome := by
  apply LP_complete A b _ (le_max_left _ _) _ _ h
  · intro i j
    have l := Finset.le_sup (f := fun j => height (A i j)) (Finset.mem_univ j)
    have r := Finset.le_sup (f := fun i => max (height (b i)) (Finset.univ.sup (fun j => height (A i j)))) (Finset.mem_univ i)
    have hle : height (A i j) ≤ inputHeight A b := l.trans ((le_max_right _ _).trans (r.trans (le_max_right _ _)))
    exact ⟨(le_max_left _ _).trans hle,(le_max_right _ _).trans hle⟩
  · intro i
    have r := Finset.le_sup (f := fun i => max (height (b i)) (Finset.univ.sup (fun j => height (A i j)))) (Finset.mem_univ i)
    have hle : height (b i) ≤ inputHeight A b := (le_max_left _ _).trans (r.trans (le_max_right _ _))
    exact ⟨(le_max_left _ _).trans hle,(le_max_right _ _).trans hle⟩

def activeA {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (H : Matrix (Fin d) (Fin d) ℚ) (sel : Fin k → Fin m) :
    Matrix (Fin (m+((d+k)+(d+k)))) (Fin (d+k)) ℚ :=
  let eq : Fin (d+k) → Vec (d+k) :=
    Fin.append (fun i => Fin.append ((H+Hᵀ) i) (fun j => -A (sel j) i))
      (fun i => Fin.append (A (sel i)) 0)
  Fin.append (fun i => Fin.append (A i) 0) (Fin.append eq (fun i => -(eq i)))

def activeB {m d k : ℕ} (b : Vec m) (c : Vec d) (sel : Fin k → Fin m) :
    Vec (m+((d+k)+(d+k))) :=
  let eq := Fin.append (-c) (b ∘ sel)
  Fin.append b (Fin.append eq (fun i => -(eq i)))

private theorem dot_append {d k : ℕ} (a x : Vec d) (b z : Vec k) :
    Fin.append a b ⬝ᵥ Fin.append x z = a ⬝ᵥ x + b ⬝ᵥ z := by
  simp [dotProduct,Fin.sum_univ_add]

theorem kkt_iff {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c x : Vec d) (sel : Fin k → Fin m) (lam : Vec k) :
    activeA A H sel *ᵥ Fin.append x lam ≤ activeB b c sel ↔
      A *ᵥ x ≤ b ∧ (∀ i, A (sel i) ⬝ᵥ x=b (sel i)) ∧
        (fun i => A (sel i) : Matrix (Fin k) (Fin d) ℚ)ᵀ *ᵥ lam = gradQ H c x := by
  let E : Matrix (Fin k) (Fin d) ℚ := fun i => A (sel i)
  let r := fun i : Fin d => (H+Hᵀ) i ⬝ᵥ x - Eᵀ i ⬝ᵥ lam
  let a := fun i : Fin k => A (sel i) ⬝ᵥ x
  change (∀ j, (activeA A H sel j) ⬝ᵥ Fin.append x lam ≤ activeB b c sel j) ↔ _
  simp only [activeA,activeB,Fin.forall_fin_add,Fin.append_left,Fin.append_right,Pi.neg_apply,
    Pi.zero_apply, dot_append, zero_dotProduct,add_zero,neg_dotProduct,neg_le_neg_iff,Function.comp_apply]
  have hl (i : Fin d) : (fun j => -A (sel j) i) ⬝ᵥ lam = -(Eᵀ i ⬝ᵥ lam) := neg_dotProduct _ _
  try simp only [hl,←sub_eq_add_neg]

  constructor
  · intro h
    obtain ⟨a₁,⟨a₂,a₃⟩,a₄,a₅⟩ := h
    refine ⟨a₁,fun i => le_antisymm (a₃ i) (a₅ i),?_⟩
    ext i
    change Eᵀ i ⬝ᵥ lam = c i + (H+Hᵀ) i ⬝ᵥ x
    linarith [a₂ i,a₄ i]
  · rintro ⟨h,b',l⟩
    have u (i : Fin d) := congrFun l i
    change ∀ i, Eᵀ i ⬝ᵥ lam = c i + (H+Hᵀ) i ⬝ᵥ x at u
    exact ⟨h,⟨fun i => by linarith [u i],fun i => (b' i).le⟩,
      fun i => by linarith [u i],fun i => (b' i).ge⟩

def attempt {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) (sel : Fin k → Fin m) : Option (Vec d) :=
  (solveLP (activeA A H sel) (activeB b c sel)).map (fun w => w ∘ Fin.castAdd k)

theorem attempt_sound {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) (sel : Fin k → Fin m) (y : Vec d)
    (h : attempt A b H c sel = some y) :
    ∃ lam, A *ᵥ y ≤ b ∧ (∀ j,A (sel j) ⬝ᵥ y=b (sel j)) ∧
      (fun i => A (sel i) : Matrix (Fin k) (Fin d) ℚ)ᵀ *ᵥ lam = gradQ H c y := by
  obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp h
  have sys := LP_sound _ _ _ w hw
  let v := w ∘ Fin.natAdd d
  have we : Fin.append y v = w := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [←eq] using congrFun eq.symm i
    · simp [v]
  refine ⟨v,(kkt_iff A b H c y sel v).mp ?_⟩
  simpa [we] using sys

theorem attempt_exists {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) (sel : Fin k → Fin m)
    (feasible : ∃ y lam, A *ᵥ y ≤ b ∧ (∀ j,A (sel j) ⬝ᵥ y=b (sel j)) ∧
      (fun i => A (sel i) : Matrix (Fin k) (Fin d) ℚ)ᵀ *ᵥ lam = gradQ H c y) :
    (attempt A b H c sel).isSome := by
  obtain ⟨y,v,h⟩ := feasible
  simpa [attempt] using solveLP_complete (activeA A H sel) (activeB b c sel)
    ⟨Fin.append y v,(kkt_iff A b H c y sel v).mpr h⟩

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- SuppExactQP
section
namespace ConstrSOSP.Supplement.FixedStep.Quadratic
open Matrix

def candidates {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) : List (Vec d) :=
  (List.range (d+1)).flatMap fun k => (rowChoices m k).filterMap (attempt A b H c)

private theorem mem_candidates {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c y : Vec d) :
    y ∈ candidates A b H c ↔ ∃ (k : ℕ) (sel : Fin k → Fin m), k ≤ d ∧ attempt A b H c sel = some y := by
  constructor
  · intro h
    obtain ⟨k,hk,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨s,_,hs⟩ := List.mem_filterMap.mp hy
    exact ⟨k,s,Nat.le_of_lt_succ (List.mem_range.mp hk),hs⟩
  · rintro ⟨k,s,hk,hs⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),List.mem_filterMap.mpr ⟨s,all_rows s,hs⟩⟩

theorem contains_minimum {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    ∃ y ∈ candidates A b H c,
      IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) (coords y) := by
  obtain ⟨k,s,ks,_,witness,min'⟩ := certifying_face A b H c hne hbdd
  obtain ⟨x,lam,hx,xe,grad⟩ := witness
  have hit := attempt_exists A b H c s ⟨x,lam,hx,fun j => congrFun xe j,grad⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨mu,fy,eq,stat⟩ := attempt_sound A b H c s y hy
  exact ⟨y,(mem_candidates A b H c y).mpr ⟨k,s,ks,hy⟩,min' y mu ⟨fy,funext eq,stat⟩⟩
def least {ι : Type*} (score : ι → ℚ) : List ι → Option ι
  | [] => none
  | a::as => match least score as with
    | none => some a
    | some b => some (if score a ≤ score b then a else b)

theorem least_cert {ι : Type*} (score : ι → ℚ) (l : List ι) :
    (least score l = none ↔ l=[]) ∧
      ∀ y, least score l = some y → y ∈ l ∧ ∀ z ∈ l, score y ≤ score z := by
  induction l with
  | nil => simp [least]
  | cons a l ih =>
    cases he : least score l with
    | none =>
      obtain rfl := ih.1.mp he
      simp [least]
    | some b =>
      obtain ⟨hb,low⟩ := ih.2 _ he
      by_cases h : score a ≤ score b
      · simp only [least,he,if_pos h,reduceCtorEq,List.cons_ne_nil,iff_self,Option.some.injEq,true_and]
        rintro y rfl
        exact ⟨List.mem_cons_self,fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ le_rfl) (fun h' => h.trans (low z h'))⟩
      · simp only [least,he,if_neg h,reduceCtorEq,List.cons_ne_nil,iff_self,Option.some.injEq,true_and]
        rintro y rfl
        exact ⟨List.mem_cons_of_mem _ hb,fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ (le_of_not_ge h)) (low z)⟩

def qvalue {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (c x : Vec d) : ℚ := c ⬝ᵥ x + x ⬝ᵥ H.mulVec x

theorem cast_qvalue {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (c x : Vec d) :
    ((qvalue H c x:ℚ):ℝ) = value (liftMat H) (coords c) (coords x) := by
  rw [qvalue,Rat.cast_add,cast_dot,cast_dot,cast_mv,value]

def QP {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) : Option (Vec d) :=
  least (qvalue H c) (candidates A b H c)

theorem QP_correct {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    ∃ y, QP A b H c = some y ∧ coords y ∈ Poly (fun i => coords (A i)) (coords b) ∧
      IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) (coords y) := by
  obtain ⟨z,hz,zm⟩ := contains_minimum A b H c hne hbdd
  have spec := least_cert (qvalue H c) (candidates A b H c)
  cases out : QP A b H c with
  | none =>
    have empty := spec.1.mp out
    simp [empty] at hz
  | some y =>
    obtain ⟨ym,low⟩ := spec.2 y out
    obtain ⟨k,s,_,status⟩ := (mem_candidates A b H c y).mp ym
    obtain ⟨_,fy,_,_⟩ := attempt_sound A b H c s y status
    have comp := low z hz
    have comp' : ((qvalue H c y:ℚ):ℝ) ≤ ((qvalue H c z:ℚ):ℝ) := by exact_mod_cast comp
    rw [cast_qvalue,cast_qvalue] at comp'
    refine ⟨y,rfl,?_,fun w hw => comp'.trans (zm hw)⟩
    intro i
    change coords (A i) ⬝ᵥ coords y ≤ (b i:ℝ)
    rw [←cast_dot]; exact_mod_cast fy i

end ConstrSOSP.Supplement.FixedStep.Quadratic
end

-- GenInstance
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching PacingComplexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open NativeCodec Many

def pairRead {A B : Type} (f : Bytes → A × Bytes) (g : Bytes → B × Bytes) (s : Bytes) :=
  let a := f s
  let b := g a.2
  ((a.1,b.1),b.2)
@[fun_prop] theorem pairReadP {A B : Type} [Coding A] [Coding B] {f : Bytes → A × Bytes} {g : Bytes → B × Bytes}
    (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) : OAI.MetricKMedian.Binary.Automatic.Poly (pairRead f g) := by
  let b := OAI.MetricKMedian.Binary.Automatic.Poly.comp hg (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd hf)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst hf) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst b)) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd b)

def block (s : Bytes) :=
  let a := natRead s
  (a.2.take a.1,a.2.drop a.1)
@[fun_prop] theorem blockP : OAI.MetricKMedian.Binary.Automatic.Poly block :=
  OAI.MetricKMedian.Binary.Automatic.Poly.pair (takeP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd natReadP) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst natReadP))
    (dropP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd natReadP) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst natReadP))
theorem block_spec (w s : Bytes) : block (encBin w.length ++ (w ++ s)) = (w,s) := by simp [block,natRead_enc]

def clock (s : Bytes) :=
  let n := s.findIdx (fun b => !b)
  (ticks s n,s.drop (n+1))
@[fun_prop] theorem clockP : OAI.MetricKMedian.Binary.Automatic.Poly clock := by
  have n : OAI.MetricKMedian.Binary.Automatic.Poly (fun s : Bytes => s.findIdx (fun b => !b)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.list_findIdx (f:=fun (_ : Bytes) (b : Bool) => !b) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.bool_not OAI.MetricKMedian.Binary.Automatic.Poly.snd) OAI.MetricKMedian.Binary.Automatic.Poly.identity
  exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : Bytes × ℕ => ticks x.1 x.2) (g:=fun s : Bytes => (s,s.findIdx (fun b => !b))) ticksP (OAI.MetricKMedian.Binary.Automatic.Poly.pair OAI.MetricKMedian.Binary.Automatic.Poly.identity n))
    (dropP OAI.MetricKMedian.Binary.Automatic.Poly.identity (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : ℕ × ℕ => x.1+x.2) (g:=fun s : Bytes => (s.findIdx (fun b => !b),1)) OAI.MetricKMedian.Binary.Automatic.Poly.nat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair n (Automatic.Poly.const 1))))
theorem clock_spec (n : ℕ) (s : Bytes) : clock (List.replicate n true ++ false::s)=(List.replicate n (),s) := by
  have eq : (List.replicate n true ++ false::s).findIdx (fun b => !b)=n := by
    induction n <;> simp [List.replicate_succ,List.findIdx_cons, *]
  simp [clock,eq,ticks,List.drop_append,List.map_const']

def rectangle (s : Bytes) :=
  let m := natRead s
  let n := natRead m.2
  let a := rows m.1 n.1 n.2
  ((m.1,n.1,a.1),a.2)
@[fun_prop] theorem rectangleP : OAI.MetricKMedian.Binary.Automatic.Poly rectangle := by
  let n := OAI.MetricKMedian.Binary.Automatic.Poly.comp natReadP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd natReadP)
  let a := OAI.MetricKMedian.Binary.Automatic.Poly.comp rowsP (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst natReadP) n)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst natReadP) (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst n) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst a))) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd a)

def matrixRows {m n : ℕ} (A : Fin m → Fin n → ℚ) : Mat := List.ofFn fun i => List.ofFn (A i)
theorem rectangle_spec {m n : ℕ} (A : Fin m → Fin n → ℚ) (s : Bytes) (hs : m ≤ s.length) :
    rectangle (encRatRect m n A ++ s)=((m,n,matrixRows A),s) := by
  have width : ∀ q ∈ matrixRows A, q.length=n := by simp [matrixRows]
  have eq := rows_spec (matrixRows A) n s width (by simp [matrixRows]; omega)
  have body : words (matrixRows A) =
      (List.finRange m).flatMap (fun i => (List.finRange n).flatMap (fun j => encRat (A i j))) := by
    simp [words,matrixRows,List.ofFn_eq_map,List.flatMap_map,Function.comp_def]
  rw [show (matrixRows A).length=m by simp [matrixRows]] at eq
  rw [body] at eq
  simp only [rectangle,encRatRect,List.append_assoc,natRead_enc,eq]

abbrev Instance := (ℚ × ℚ) × ((ℕ × ℕ × Mat) × List ℚ) × (ℚ × ℚ × ℚ) × (List Unit × Bytes × Bytes × Bytes)
def instanceRead : Bytes → Instance × Bytes := pairRead (pairRead ratRead ratRead)
  (pairRead (pairRead rectangle vector) (pairRead (pairRead ratRead (pairRead ratRead ratRead))
    (pairRead clock (pairRead block (pairRead block block)))))
theorem instanceP : OAI.MetricKMedian.Binary.Automatic.Poly instanceRead :=
  pairReadP (pairReadP ratReadP ratReadP) (pairReadP (pairReadP rectangleP vectorP)
    (pairReadP (pairReadP ratReadP (pairReadP ratReadP ratReadP)) (pairReadP clockP (pairReadP blockP (pairReadP blockP blockP)))))

end ConstrSOSP.Supplement.GenWire
end

-- GenOutput
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching NativeCodec
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def vectorWrite (xs : List ℚ) := encBin xs.length ++ xs.flatMap encRat
@[fun_prop] theorem vectorWriteP : OAI.MetricKMedian.Binary.Automatic.Poly vectorWrite := by
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : Bytes × Bytes => x.1 ++ x.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp encBinP OAI.MetricKMedian.Binary.Automatic.Poly.list_length)
      (OAI.MetricKMedian.Binary.Automatic.Poly.list_flatMap (f:=fun (_ : List ℚ) (r : ℚ) => encRat r) (OAI.MetricKMedian.Binary.Automatic.Poly.comp encRatP OAI.MetricKMedian.Binary.Automatic.Poly.snd) OAI.MetricKMedian.Binary.Automatic.Poly.identity))
theorem vectorWrite_ofFn {d : ℕ} (x : Fin d → ℚ) : vectorWrite (List.ofFn x) = encRatVec d x := by
  simp [vectorWrite,encRatVec,List.ofFn_eq_map,List.flatMap_map]

def square (s : Bytes) := let h := natRead s; rows h.1 h.1 h.2
@[fun_prop] theorem squareP : OAI.MetricKMedian.Binary.Automatic.Poly square :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ × ℕ × Bytes => rows p.1 p.2.1 p.2.2) (g:=fun s : Bytes => ((natRead s).1,natRead s)) rowsP (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst natReadP) natReadP)
theorem square_spec {n : ℕ} (a : Fin n → Fin n → ℚ) (s : Bytes) :
    square (encRatMatrix n a ++ s) = (matrixRows a,s) := by
  have body : words (matrixRows a) = (List.finRange n).flatMap
      (fun i => (List.finRange n).flatMap (fun j => encRat (a i j))) := by
    simp [words,matrixRows,List.ofFn_eq_map,List.flatMap_map]
  have each (r : List ℚ) (hr : r ∈ matrixRows a) : r.length=n := by
    simpa [matrixRows] using (show ∀ q ∈ matrixRows a, q.length=n by simp [matrixRows]) r hr
  have budget : (matrixRows a).length ≤ (words (matrixRows a) ++ s).length := by
    by_cases hn : n=0
    · simp [matrixRows,hn]
    · have delta (r : List ℚ) (h : r ∈ matrixRows a) : 1≤(r.flatMap encRat).length := by
        have h1 := rats_long r
        have h2 := each r h
        omega
      have gen (rs : Mat) (hr : ∀ r ∈ rs, 1≤(r.flatMap encRat).length) : rs.length ≤ (words rs).length := by
        induction rs with
        | nil => rfl
        | cons r rs ih =>
          have a1 := hr r (by simp)
          have a2 := ih (fun y hy => hr y (by simp [hy]))
          change rs.length+1 ≤ ((r.flatMap encRat) ++ words rs).length
          rw [List.length_append]
          omega
      exact (gen _ delta).trans (by simp)
  have h := rows_spec (matrixRows a) n s each budget
  rw [show (matrixRows a).length=n by simp [matrixRows],body] at h
  simpa only [square,encRatMatrix,List.append_assoc,natRead_enc] using h

end ConstrSOSP.Supplement.GenWire
end

-- GenEval
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching NativeCodec
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {A : Type} [Coding A]
abbrev Oracle := List Unit × Bytes × Bytes × Bytes
abbrev Values := ℚ × List ℚ × Mat
def evalData (K : ℕ) (p : Oracle) (x : List ℚ) : Values :=
  let w := vectorWrite x
  ((ratRead (NativeMachine.evaluate K p.1 p.2.1 w).2).1,
   (vector (NativeMachine.evaluate K p.1 p.2.2.1 w).2).1,
   (square (NativeMachine.evaluate K p.1 p.2.2.2 w).2).1)
theorem evalDataP (K : ℕ) {o : A → Oracle} {x : A → List ℚ} (ho : OAI.MetricKMedian.Binary.Automatic.Poly o) (hx : OAI.MetricKMedian.Binary.Automatic.Poly x) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => evalData K (o a) (x a)) := by
  let w := OAI.MetricKMedian.Binary.Automatic.Poly.comp vectorWriteP hx
  have clk := OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst ho
  have codes := OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd ho
  have f := NativeMachine.evaluateP K clk (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst codes) w
  have g := NativeMachine.evaluateP K clk (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd codes)) w
  have h := NativeMachine.evaluateP K clk (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd codes)) w
  exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp ratReadP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd f)))
    (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp vectorP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd g)))
      (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp squareP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd h))))

theorem evalData_iff_witness {d K T : ℕ} {f g H : Bytes} {x grad : Fin d → ℚ} {v : ℚ} {hess : Fin d → Fin d → ℚ}
    (ok : EvalsD d K T f g H x v grad hess) :
      evalData K (List.replicate T (),f,g,H) (List.ofFn x)=(v,List.ofFn grad,matrixRows hess) := by
  have run {c w o : Bytes} (hc : RunOut K T c w o) :
      NativeMachine.evaluate K (List.replicate T ()) c w = (true,o) := by
    apply (NativeMachine.evaluate_iff K _ c w o _).mpr
    · simpa using hc
    · obtain ⟨M,e,_⟩ := hc
      exact ⟨M,e⟩
  have hf := run ok.1
  have hg := run ok.2.1
  have hh := run ok.2.2
  have rv := ratRead_enc v []
  have gv := vector_spec grad []
  have hv := square_spec hess []
  simp only [List.append_nil] at rv gv hv
  simp only [evalData,vectorWrite_ofFn,hf,hg,hh,rv,gv,hv]
end ConstrSOSP.Supplement.GenWire
end

-- GenAnswer
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {A : Type} [Coding A]
def mark (w : Bytes) := Word.value (w++[true])
theorem markP : Automatic.Poly mark :=
  OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=Word.value) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program BooleanLists.valueProgram)
    (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun x : Bytes × Bytes => x.1++x.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair OAI.MetricKMedian.Binary.Automatic.Poly.identity (Automatic.Poly.const [true])))
theorem mark_inj : Function.Injective mark := by
  intro w s h
  have he := congrArg Nat.bits h
  change (Word.value (w++[true])).bits=(Word.value (s++[true])).bits at he
  simpa [Word.bits_value _ (by simp : (w ++ [true]).getLast? ≠ some false),
    Word.bits_value _ (by simp : (s ++ [true]).getLast? ≠ some false)] using he
theorem eqBytesP {f g : A → Bytes} (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) (hg : OAI.MetricKMedian.Binary.Automatic.Poly g) : OAI.MetricKMedian.Binary.Automatic.Poly (fun a => decide (f a=g a)) := by
  simpa only [mark_inj.eq_iff] using OAI.MetricKMedian.Binary.Automatic.Poly.nat_eq_comp (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=mark) markP hf) (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=mark) markP hg)

def candidates (s : Bytes) : (List ℚ × List ℚ) :=
  let a := vector s.tail
  (a.1,(vector a.2).1)
theorem candidatesP : OAI.MetricKMedian.Binary.Automatic.Poly candidates := by
  have a := OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=vector) vectorP (OAI.MetricKMedian.Binary.Automatic.Poly.list_tail (α:=Bool))
  exact OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst a) (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.comp vectorP (OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.snd a)))
def answerWrite (b : Bool) (x y : List ℚ) : Bytes :=
  if b then true::(vectorWrite x ++ vectorWrite y) else false::vectorWrite x
theorem answerWriteP {b : A → Bool} {x y : A → List ℚ} (hb : OAI.MetricKMedian.Binary.Automatic.Poly b) (hx : OAI.MetricKMedian.Binary.Automatic.Poly x) (hy : OAI.MetricKMedian.Binary.Automatic.Poly y) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => answerWrite (b a) (x a) (y a)) := by
  have a := OAI.MetricKMedian.Binary.Automatic.Poly.comp vectorWriteP hx
  have c := OAI.MetricKMedian.Binary.Automatic.Poly.comp vectorWriteP hy
  let cons (k : Bool) {f : A → Bytes} (h : OAI.MetricKMedian.Binary.Automatic.Poly f) : OAI.MetricKMedian.Binary.Automatic.Poly (fun a => k::f a) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Bool × Bytes => p.1::p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_cons (OAI.MetricKMedian.Binary.Automatic.Poly.pair (Automatic.Poly.const k) h)
  exact OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop (by simpa using hb)
    (cons true (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : Bytes × Bytes => p.1++p.2) OAI.MetricKMedian.Binary.Automatic.Poly.list_append (OAI.MetricKMedian.Binary.Automatic.Poly.pair a c))) (cons false a)

theorem candidates_one {d : ℕ} (v : Fin d → ℚ) :
    (candidates (false::encRatVec d v)).1=List.ofFn v := by
  simpa [candidates] using congrArg Prod.fst (vector_spec v [])
theorem candidates_two {d : ℕ} (v w : Fin d → ℚ) :
    candidates (true::(encRatVec d v ++ encRatVec d w))=(List.ofFn v,List.ofFn w) := by
  have h := vector_spec w []
  simp only [List.append_nil] at h
  simp [candidates,vector_spec,h]

theorem as_vector (xs : List ℚ) {d : ℕ} (h : xs.length=d) :
    ∃ v : Fin d → ℚ, List.ofFn v=xs := by
  subst d
  exact ⟨xs.get,List.ofFn_get xs⟩

end ConstrSOSP.Supplement.GenWire
end

-- GenInstanceSpec
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching PacingComplexity NativeCodec
variable {m d : ℕ}

def rawData (eg eh : ℚ) (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (L L1 L2 : ℚ) (T : ℕ) (f g H : Bytes) : Instance :=
  ((eg,eh),((m,d,matrixRows A),List.ofFn b),(L,L1,L2),(List.replicate T (),f,g,H))

theorem vector_long (v : Fin m → ℚ) : m ≤ (encRatVec m v).length := by
  have eq : (List.finRange m).flatMap (fun j => encRat (v j)) = (List.ofFn v).flatMap encRat := by
    simp [List.ofFn_eq_map,List.flatMap_map,Function.comp_def]
  have l := rats_long (List.ofFn v)
  simp only [List.length_ofFn] at l
  simp only [encRatVec,List.length_append,eq]
  omega

theorem instance_spec (eg eh : ℚ) (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ)
    (L L1 L2 : ℚ) (T : ℕ) (f g H s : Bytes) :
    instanceRead (encInstGen eg eh m d A b L L1 L2 T f g H ++ s) =
      (rawData eg eh A b L L1 L2 T f g H,s) := by
  let tail := encRat L ++ (encRat L1 ++ (encRat L2 ++ (List.replicate T true ++ false::(encBin f.length ++
    (f ++ (encBin g.length ++ (g ++ (encBin H.length ++ (H++s)))))))))
  have bounds : m ≤ (encRatVec m b ++ tail).length := by have h := vector_long b; simp; omega
  have rr := rectangle_spec A (encRatVec m b ++ tail) bounds
  simp only [tail] at rr
  simp only [instanceRead,pairRead,encInstGen,List.append_assoc,List.cons_append,List.nil_append,ratRead_enc,
    rr,vector_spec,clock_spec,block_spec,rawData]

end ConstrSOSP.Supplement.GenWire
end

-- SuppNativeInterpolation
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial
set_option autoImplicit false
variable {n : ℕ}
private theorem interpolate (p : Polynomial ℤ) (h : p.natDegree ≤ n) :
    coefficients (List.ofFn fun t : Fin (n+1) => p.eval (t.val : ℤ)) =
      List.ofFn (fun j : Fin (n+1) => (vand (n+1)).det * p.coeff j) := by
  convert scaled_coefficient_table (n:=n+1) (fun j => p.coeff j.val) using 2 with i
  apply congrArg List.ofFn
  funext i
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr h)]
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => p.coeff k * (i.val : ℤ)^k) (n+1)).symm

def shiftMat (m : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) := Matrix.scalar (Fin n) (t:ℤ) - m
theorem pencil_pack (m : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) :
    pencil (pack m) t = pack (shiftMat m t) := by
  unfold pencil
  rw [show (pack m).length = n by simp [pack],table_rows]
  congr 1
  ext i j
  change (if i.val = j.val then (t:ℤ) else 0) - entry (pack m) i j = Matrix.scalar (Fin n) (t:ℤ) i j - m i j
  rw [entry_pack]
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Fin.ext_iff]

theorem charCoeffs_pack (m : Matrix (Fin n) (Fin n) ℤ) :
    charCoeffs (pack m) = List.ofFn fun j : Fin (n+1) => (vand (n+1)).det * m.charpoly.coeff j := by
  have h := interpolate (n:=n) m.charpoly (by simp)
  rw [← h]
  unfold charCoeffs nodeList
  simp only [pack,List.length_ofFn, range_map]
  congr 1
  apply congrArg List.ofFn
  funext t
  change det (pencil (pack m) t) = m.charpoly.eval (t.val : ℤ)
  rw [pencil_pack, pack, det_rows, m.eval_charpoly]; rfl

theorem adjPencil_pack (m : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) (i j : Fin n) :
    adjPencil (pack m) t i j = pack ((shiftMat m t).updateRow j (Pi.single i 1)) := by
  unfold adjPencil
  rw [show (pack m).length = n by simp [pack],table_rows]
  congr 1
  ext r c
  rw [Matrix.updateRow_apply]
  by_cases hr : r = j
  · subst r
    simp [Pi.single_apply,Fin.ext_iff,eq_comm]
  · have hr' : r.val ≠ j.val := fun eq => hr (Fin.ext eq)
    simp only [hr,hr',if_false]
    change (if r.val = c.val then (t:ℤ) else 0) - entry (pack m) r c = Matrix.scalar (Fin n) (t:ℤ) r c - m r c
    rw [entry_pack]
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Fin.ext_iff]

noncomputable def adjPoly (m : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : Polynomial ℤ :=
  m.charmatrix.adjugate i j

theorem adj_eval (m : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) (i j : Fin n) :
    (adjPoly m i j).eval (t:ℤ) = (shiftMat m t).adjugate i j := by
  simp only [adjPoly,Matrix.adjugate_apply,← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  change ((m.charmatrix.updateRow j (Pi.single i 1)) r c).eval (t:ℤ) = ((shiftMat m t).updateRow j (Pi.single i 1)) r c
  simp only [Matrix.updateRow_apply]
  by_cases h : r = j
  · simp only [h,if_true,Pi.single_apply]
    by_cases hc : c = i <;> simp [hc,eq_comm]
  · simp only [h,if_false,Matrix.charmatrix,shiftMat,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
    by_cases hc : r = c <;> simp [hc]

theorem adj_degree (m : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (adjPoly m i j).natDegree ≤ n := by
  let a : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).updateRow j 0
  let b : Matrix (Fin n) (Fin n) ℤ := (-m).updateRow j (Pi.single i 1)
  have eqn : m.charmatrix.updateRow j (Pi.single i 1) = (X : Polynomial ℤ) • a.map C + b.map C := by
    ext r c
    simp only [Matrix.updateRow_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,a,b]
    by_cases hr : r = j
    · subst r
      simp [Pi.single_apply]

    · simp [hr, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.map_apply]
      split <;> simp_all <;> ring
  rw [adjPoly, Matrix.adjugate_apply,eqn]
  simpa using Polynomial.natDegree_det_X_add_C_le a b

theorem adjCoeffs_pack (m : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    adjCoeffs (pack m) i j = List.ofFn fun k : Fin (n+1) => (vand (n+1)).det * (adjPoly m i j).coeff k := by
  rw [← interpolate _ (adj_degree m i j)]
  unfold adjCoeffs nodeList
  simp only [pack,List.length_ofFn, range_map]
  congr 1
  apply congrArg List.ofFn
  funext t
  change det (adjPencil (pack m) t i j) = (adjPoly m i j).eval _
  rw [adjPencil_pack, pack, det_rows, adj_eval, Matrix.adjugate_apply]

end ConstrSOSP.Supplement.NativeGram
end

-- SuppNativeProjector
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial
set_option autoImplicit false

noncomputable def order (m : Mat) := (charCoeffs m).findIdx fun z => !(decide (z = 0))
@[fun_prop] theorem orderP : OAI.MetricKMedian.Binary.Automatic.Poly order := by
  unfold order
  apply OAI.MetricKMedian.Binary.Automatic.Poly.list_findIdx (as:=charCoeffs) _ charCoeffsP
  exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun b : Bool => !b) OAI.MetricKMedian.Binary.Automatic.Poly.bool_not (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℤ × ℤ => decide (p.1 = p.2)) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.intEQ) (OAI.MetricKMedian.Binary.Automatic.Poly.pair OAI.MetricKMedian.Binary.Automatic.Poly.snd (Automatic.Poly.const (0 : ℤ))))

noncomputable def projector (m : Mat) := table (List.range m.length) (List.range m.length) fun i j =>
  if order m = 0 then 0 else (adjCoeffs m i j)[order m - 1]?.getD 0
@[fun_prop] theorem projectorP : OAI.MetricKMedian.Binary.Automatic.Poly projector := by
  unfold projector
  apply tableP OAI.MetricKMedian.Binary.Automatic.Poly.list_indices OAI.MetricKMedian.Binary.Automatic.Poly.list_indices
  apply OAI.MetricKMedian.Binary.Automatic.Poly.ite_prop
  · exact OAI.MetricKMedian.Binary.Automatic.Poly.nat_eq_comp (OAI.MetricKMedian.Binary.Automatic.Poly.comp orderP (by fun_prop)) (Automatic.Poly.const 0)
  · exact Automatic.Poly.const 0
  · apply OAI.MetricKMedian.Binary.Automatic.Poly.list_getD_comp
    · apply adjCoeffsP <;> fun_prop
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun p : ℕ × ℕ => p.1 - p.2) OAI.MetricKMedian.Binary.Automatic.Poly.nat_sub (OAI.MetricKMedian.Binary.Automatic.Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.comp orderP (by fun_prop)) (Automatic.Poly.const 1))

theorem order_pack {n : ℕ} (m : Matrix (Fin n) (Fin n) ℤ) :
    order (pack m) = m.charpoly.natTrailingDegree := by
  unfold order
  rw [charCoeffs_pack]
  have h : m.charpoly.natTrailingDegree ≤ n := by simpa using m.charpoly.natTrailingDegree_le_natDegree
  apply (List.findIdx_eq (by simpa using Nat.lt_succ_iff.mpr h)).mpr
  constructor
  · rw [List.getElem_ofFn]
    simp [vand_ne_zero, coeff_natTrailingDegree_ne_zero.mpr m.charpoly_monic.ne_zero]
  · intro i hi
    rw [List.getElem_ofFn]
    simp [coeff_eq_zero_of_lt_natTrailingDegree hi]

noncomputable def adjFilter {n : ℕ} (m : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if m.charpoly.natTrailingDegree = 0 then 0 else
    (vand (n+1)).det * (adjPoly m i j).coeff (m.charpoly.natTrailingDegree-1)
theorem projector_pack {n : ℕ} (m : Matrix (Fin n) (Fin n) ℤ) : projector (pack m) = pack (adjFilter m) := by
  unfold projector
  rw [show (pack m).length = n by simp [pack], table_rows]
  congr 1
  ext i j
  rw [order_pack, adjCoeffs_pack]
  have h : m.charpoly.natTrailingDegree ≤ n := by simpa using m.charpoly.natTrailingDegree_le_natDegree
  have h' : m.charpoly.natTrailingDegree-1 < n+1 := by omega
  simp only [adjFilter,List.getElem?_ofFn,dif_pos h',Option.getD_some]

end ConstrSOSP.Supplement.NativeGram
end

-- SuppNativeCurvature
section
namespace ConstrSOSP.Supplement.NativeGram
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {A : Type} [Coding A]
private theorem qadd {f g : A → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x + g x) := Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1 + p.2) Automatic.Poly.rat_add (Automatic.Poly.pair hf hg)
private theorem qmul {f g : A → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x * g x) := Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1 * p.2) Automatic.Poly.rat_mul (Automatic.Poly.pair hf hg)
def qentry (m : QMat) (i j : ℕ) : ℚ := (m[i]?.getD [])[j]?.getD 0
@[fun_prop] theorem qentryP {m : A → QMat} {i j : A → ℕ} (hm : Automatic.Poly m) (hi : Automatic.Poly i) (hj : Automatic.Poly j) :
    Automatic.Poly (fun a => qentry (m a) (i a) (j a)) :=
    Automatic.Poly.list_getD_comp 0 (Automatic.Poly.list_getD_comp [] hm hi) hj

def qfeature (h : QMat) (eps : ℚ) : QMat :=
  let ds := List.range h.length
  ds.map fun i => ds.map fun j => qentry h i j + qentry h j i + (if i = j then eps + eps else 0)
@[fun_prop] theorem qfeatureP : Automatic.Poly (fun p : QMat × ℚ => qfeature p.1 p.2) := by
  unfold qfeature
  have idx : Automatic.Poly (fun h : QMat => List.range h.length) := Automatic.Poly.list_indices
  apply Automatic.Poly.list_map _ (Automatic.Poly.comp idx Automatic.Poly.fst)
  apply Automatic.Poly.list_map _ (Automatic.Poly.comp idx (by fun_prop))
  apply qadd
  · apply qadd <;> (apply qentryP <;> fun_prop)
  · apply Automatic.Poly.ite_prop
    · apply Automatic.Poly.nat_eq_comp <;> fun_prop
    · apply qadd <;> fun_prop
    · exact Automatic.Poly.const 0

def rowDot (row : List ℚ) (x : List ℚ) : ℚ :=
  ((List.range x.length).map fun j => (row[j]?.getD 0) * (x[j]?.getD 0)).sum
@[fun_prop] theorem rowDotP {r x : A → List ℚ} (hr : Automatic.Poly r) (hx : Automatic.Poly x) :
    Automatic.Poly (fun a => rowDot (r a) (x a)) := by
  apply Automatic.Poly.comp (f:=List.sum) (Automatic.Poly.of_program PolyProgram.ratSum)
  apply Automatic.Poly.list_map _ (Automatic.Poly.comp (f:=fun z : List ℚ => List.range z.length) Automatic.Poly.list_indices hx)
  apply qmul
  · exact Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hr Automatic.Poly.fst) Automatic.Poly.snd
  · exact Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hx Automatic.Poly.fst) Automatic.Poly.snd

def active (rows : QMat) (bounds x : List ℚ) : QMat :=
  ((List.range rows.length).filter fun i => decide (rowDot (rows[i]?.getD []) x = bounds[i]?.getD 0)).map fun i => rows[i]?.getD []
@[fun_prop] theorem activeP [Inhabited A] {r : A → QMat} {b x : A → List ℚ}
    (hr : Automatic.Poly r) (hb : Automatic.Poly b) (hx : Automatic.Poly x) :
    Automatic.Poly (fun a => active (r a) (b a) (x a)) := by
  unfold active
  apply Automatic.Poly.list_map (Automatic.Poly.list_getD_comp [] (Automatic.Poly.comp hr Automatic.Poly.fst) Automatic.Poly.snd)
  apply Automatic.Poly.list_filter _ (Automatic.Poly.comp (f:=fun z : QMat => List.range z.length) Automatic.Poly.list_indices hr)
  apply Automatic.Poly.rat_eq_comp
  · exact rowDotP (Automatic.Poly.list_getD_comp [] (Automatic.Poly.comp hr Automatic.Poly.fst) Automatic.Poly.snd) (Automatic.Poly.comp hx Automatic.Poly.fst)
  · exact Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hb Automatic.Poly.fst) Automatic.Poly.snd

noncomputable def pos : Mat → Bool := Classical.choose InfoLossLAR.WorstCase.RegevSketch.native_integer_psd_test
@[fun_prop] theorem posP : Automatic.Poly pos := (Classical.choose_spec InfoLossLAR.WorstCase.RegevSketch.native_integer_psd_test).1
theorem pos_pack {n : ℕ} (m : Matrix (Fin n) (Fin n) ℤ) : pos (pack m) = true ↔ m.PosSemidef :=
  (Classical.choose_spec InfoLossLAR.WorstCase.RegevSketch.native_integer_psd_test).2 n m

noncomputable def curvature (r : QMat) (b x : List ℚ) (h : QMat) (eps : ℚ) : Bool :=
  let z := clearMatrix (active r b x)
  let p := projector (gram (x.map (fun _ => ())) z)
  pos (sandwich p (clearMatrix (qfeature h eps)))
@[fun_prop] theorem curvatureP [Inhabited A] {r h : A → QMat} {b x : A → List ℚ} {eps : A → ℚ}
    (hr : Automatic.Poly r) (hb : Automatic.Poly b) (hx : Automatic.Poly x)
    (hh : Automatic.Poly h) (he : Automatic.Poly eps) :
    Automatic.Poly (fun a => curvature (r a) (b a) (x a) (h a) (eps a)) := by
  have dims : Automatic.Poly (fun a => (x a).map (fun _ => ())) :=
    Automatic.Poly.list_map (f:=fun (_ : A) (_ : ℚ) => ()) (Automatic.Poly.const ()) hx
  have B := Automatic.Poly.comp (f:=clearMatrix) clearMatrixP (activeP hr hb hx)
  have G := Automatic.Poly.comp (f:=fun p : List Unit × Mat => gram p.1 p.2) gramP (Automatic.Poly.pair dims B)
  have P := Automatic.Poly.comp (f:=projector) projectorP G
  have H := Automatic.Poly.comp (f:=clearMatrix) clearMatrixP (Automatic.Poly.comp (f:=fun p : QMat × ℚ => qfeature p.1 p.2) qfeatureP (Automatic.Poly.pair hh he))
  have S := Automatic.Poly.comp (f:=fun p : Mat × Mat => sandwich p.1 p.2) sandwichP (Automatic.Poly.pair P H)
  exact Automatic.Poly.comp (f:=pos) posP S

end ConstrSOSP.Supplement.NativeGram
end

-- SuppNativeCurvatureSpec
section
namespace ConstrSOSP.Supplement.NativeGram
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {r d : ℕ}
abbrev QVec (n : ℕ) := Fin n → ℚ
abbrev Rect (m n : ℕ) (T : Type) := Matrix (Fin m) (Fin n) T

theorem rowDot_vec (a x : QVec d) : rowDot (List.ofFn a) (List.ofFn x) = a ⬝ᵥ x := by
  simp only [rowDot,List.length_ofFn,range_map,List.sum_ofFn, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

theorem active_vecs (a : Rect r d ℚ) (b : QVec r) (x : QVec d) :
    active (qrows a) (List.ofFn b) (List.ofFn x) = (ActiveKernel.activeRows a b x).map List.ofFn := by
  have idx : List.range r = (List.finRange r).map Fin.val := by
    simpa only [← List.ofFn_eq_map,List.map_id_fun,id_eq] using (range_map r id)
  unfold active ActiveKernel.activeRows
  rw [show (qrows a).length = r by simp [qrows],idx,List.filter_map]
  simp only [List.map_map]
  have proj (i : Fin r) : ((qrows a)[i.val]?).getD [] = List.ofFn (a i) := by simp [qrows,i.isLt]
  have val (i : Fin r) : ((List.ofFn b)[i.val]?).getD 0 = b i := by simp [i.isLt]
  simp only [Function.comp_def,proj,val,rowDot_vec]

def activeMatrix (a : Rect r d ℚ) (b : QVec r) (x : QVec d) : Rect (ActiveKernel.activeRows a b x).length d ℚ :=
  fun i => (ActiveKernel.activeRows a b x).get i
theorem active_rows_matrix (a : Rect r d ℚ) (b : QVec r) (x : QVec d) :
    active (qrows a) (List.ofFn b) (List.ofFn x) = qrows (activeMatrix a b x) := by
  rw [active_vecs]
  simp [qrows,activeMatrix]

def symmetricH (h : Rect d d ℚ) (eps : ℚ) := h + h.transpose + (2*eps) • (1 : Rect d d ℚ)
theorem qfeature_rows (h : Rect d d ℚ) (eps : ℚ) : qfeature (qrows h) eps = qrows (symmetricH h eps) := by
  unfold qfeature
  rw [show (qrows h).length = d by simp [qrows],range_map]
  unfold qrows
  apply congrArg List.ofFn
  funext i
  rw [range_map]
  apply congrArg List.ofFn
  funext j
  by_cases hij : i = j
  · subst j; simp [qentry,symmetricH,i.isLt,two_mul]
  · have hn : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
    simp [qentry,symmetricH,i.isLt,j.isLt,hij,hn]

def clearRect {m n : ℕ} (b : Rect m n ℚ) : Rect m n ℤ :=
  fun i j => ActiveKernel.integerize (fun p : Fin m × Fin n => b p.1 p.2) (i,j)

noncomputable def decisionMatrix (a : Rect r d ℚ) (b : QVec r) (x : QVec d) (h : Rect d d ℚ) (eps : ℚ) :=
  let B := clearRect (activeMatrix a b x)
  let P := adjFilter (B.transpose * B)
  P.transpose * (clearRect (symmetricH h eps) * P)

theorem curvature_matrix (a : Rect r d ℚ) (b : QVec r) (x : QVec d) (h : Rect d d ℚ) (eps : ℚ) :
    curvature (qrows a) (List.ofFn b) (List.ofFn x) (qrows h) eps = true ↔ (decisionMatrix a b x h eps).PosSemidef := by
  let B := clearRect (activeMatrix a b x)
  let Z := clearRect (symmetricH h eps)
  have hz : clearMatrix (qfeature (qrows h) eps) = pack Z :=
    (congrArg clearMatrix (qfeature_rows h eps)).trans (clearMatrix_rows (symmetricH h eps))
  have hr : clearMatrix (active (qrows a) (List.ofFn b) (List.ofFn x)) = rows B :=
    (congrArg clearMatrix (active_rows_matrix a b x)).trans (clearMatrix_rows (activeMatrix a b x))
  have gr := gram_rows B ((List.ofFn x).map (fun _ => ())) (by simp)
  have pr := projector_pack (B.transpose * B)
  let P := adjFilter (B.transpose * B)
  change pos (sandwich (projector (gram _ (clearMatrix _))) (clearMatrix _)) = true ↔ (P.transpose * (Z * P)).PosSemidef
  rw [hr,hz,gr,pr,sandwich_pack,pos_pack]

end ConstrSOSP.Supplement.NativeGram
end

-- SuppNativeEngine
section
namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Quadratic Matrix

/-- The executable list checker ranges over precisely the tuples of feasible Cramer candidates. -/
theorem typed_someList {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (test : Fin (d+2) → Rows → Bool) :
    someList d (enumerate d (pack A) (List.ofFn b)) test = true ↔
      ∃ (k : Fin (d+2)) (v : Fin k → Vec d),
        (∀ i, v i ∈ vertices A b) ∧ test k (pack v)=true := by
  rw [someList_iff]
  constructor
  · rintro ⟨k,rows,len,listed,ok⟩
    let fetch := fun i : Fin k => rows.get (Fin.cast len.symm i)
    have mem (i : Fin k) := listed _ (List.get_mem rows (Fin.cast len.symm i))
    choose v hv eq using fun i : Fin k => (listed_iff A b (fetch i)).mp (mem i)
    have he : pack v=rows := by
      apply List.ext_getElem
      · simp [pack,len]
      · intro i hi hj
        have ik : i < k := by simpa only [←len] using hj
        have hh := eq ⟨i,ik⟩
        simpa [pack,fetch] using hh
    exact ⟨k,v,hv,by simpa only [he] using ok⟩
  · rintro ⟨k,v,inside,hv⟩
    refine ⟨k,pack v,by simp [pack],?_,hv⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (listed_iff _ _ _).mpr ⟨v i,inside i,rfl⟩

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Matrix Quadratic

def digitBound (q : ℚ) : ℕ := 1 + q.num.natAbs + q.den

def dataBound (A : Rows) (b : List ℚ) : ℕ :=
  ((b ++ A.flatten).map digitBound).prod

def cubeRows (d : ℕ) : Rows := List.ofFn (fun i : Fin d => List.ofFn (fun j : Fin d => if i=j then (1:ℚ) else 0)) ++
  List.ofFn (fun i : Fin d => List.ofFn (fun j : Fin d => if i=j then (-1:ℚ) else 0))

def proposals (d : ℕ) (A : Rows) (b : List ℚ) : Rows :=
  let C := sizeBound d (dataBound A b)
  enumerate d (A ++ cubeRows d) (b ++ List.replicate (d+d) (C:ℚ))

variable {α : Type} [Coding α]

theorem flattenP {β : Type} [Coding β] [Inhabited β] {f : α → List (List β)} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).flatten) := by
  simpa only [List.flatMap_id'] using
    Automatic.Poly.list_flatMap (f := fun (_ : α) (v : List β) => v) Automatic.Poly.snd hf

theorem appendP {β : Type} [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x ++ g x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair hf hg)
private theorem addN {f g : α → ℕ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun a => f a+g a) := Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair hf hg)
private theorem mulN {f g : α → ℕ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun a => f a*g a) := Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair hf hg)

private theorem powN (n : ℕ) {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x)^n) := by
  induction n with
  | zero => simpa using (Automatic.Poly.const (α := α) (1:ℕ))
  | succ n ih => simpa only [pow_succ] using mulN ih hf

theorem dataBoundP : Automatic.Poly (fun x : Rows × List ℚ => dataBound x.1 x.2) := by
  have dg : Automatic.Poly digitBound := by
    unfold digitBound
    apply addN
    · exact addN (Automatic.Poly.const _) (Automatic.Poly.of_program (PolyProgram.ratNum.comp PolyProgram.intAbs))
    · exact Automatic.Poly.of_program PolyProgram.ratDen
  unfold dataBound
  apply Automatic.Poly.comp (f := List.prod) ConstrSOSP.Supplement.NativeGram.natProdP
  apply Automatic.Poly.list_map (f := fun (_ : Rows × List ℚ) (x : ℚ) => digitBound x) (Automatic.Poly.comp dg Automatic.Poly.snd)
  exact appendP Automatic.Poly.snd (flattenP Automatic.Poly.fst)
theorem proposalsP (d : ℕ) : Automatic.Poly (fun x : Rows × List ℚ => proposals d x.1 x.2) := by
  unfold proposals
  apply Automatic.Poly.comp (enumerateP d) (g := fun x : Rows × List ℚ =>
    (x.1 ++ cubeRows d, x.2 ++ List.replicate (d+d) (sizeBound d (dataBound x.1 x.2):ℚ)))
  apply Automatic.Poly.pair
  · exact appendP Automatic.Poly.fst (Automatic.Poly.const _)
  · apply appendP Automatic.Poly.snd
    have h : Automatic.Poly (fun x : Rows × List ℚ => (sizeBound d (dataBound x.1 x.2):ℚ)) :=
      Automatic.Poly.comp Automatic.Poly.rat_ofNat (mulN (Automatic.Poly.const _) (powN d (powN (d+2) dataBoundP)))
    simpa using tupleP (d := d+d) (fun (_ : Fin (d+d)) (x : Rows × List ℚ) => (sizeBound d (dataBound x.1 x.2):ℚ)) (fun _ => h)

theorem bound_ge (l : List ℚ) : 1 ≤ (l.map digitBound).prod ∧ ∀ q ∈ l, digitBound q ≤ (l.map digitBound).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq : 1 ≤ digitBound q := by unfold digitBound; omega
    have a := Nat.mul_le_mul_left (digitBound q) ih.1
    have b := Nat.mul_le_mul_right (l.map digitBound).prod hq
    simp only [List.map_cons,List.prod_cons,List.mem_cons] at *
    exact ⟨by nlinarith [Nat.mul_le_mul hq ih.1],fun x hx => hx.elim (fun e => by simpa [e] using a)
      (fun h => (ih.2 x h).trans (by simpa using b))⟩

private theorem append_packed {m n : ℕ} {γ : Type} (a : Fin m → γ) (b : Fin n → γ) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := List.ofFn_fin_append _ _

theorem pack_append {m n d : ℕ} (A : Fin m → Vec d) (B : Fin n → Vec d) :
    pack (Fin.append A B) = pack A ++ pack B := by
  change List.ofFn (fun i => List.ofFn (Fin.append A B i)) = _
  rw [List.ofFn_comp' (Fin.append A B) List.ofFn,List.ofFn_fin_append,List.map_append]
  simp only [pack,←List.ofFn_comp']
theorem proposals_spec {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) :
    (∀ y ∈ proposals d (pack A) (List.ofFn b), ∃ x : Vec d, List.ofFn x=y ∧ A *ᵥ x ≤ b) ∧
      ((∃ x, A *ᵥ x ≤ b) → proposals d (pack A) (List.ofFn b) ≠ []) := by
  let B := dataBound (pack A) (List.ofFn b)
  let C := sizeBound d B
  have mats : pack (boxA A) = pack A ++ cubeRows d := by
    rw [boxA,pack_append,pack_append]
    congr 1
    unfold pack cubeRows
    simp only [Matrix.neg_apply,one_apply]
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    split <;> simp_all
  have rhs : List.ofFn (boxB b d C) = List.ofFn b ++ List.replicate (d+d) (C:ℚ) := by
    simp only [boxB,append_packed,List.ofFn_const,List.replicate_add]
  have eq : proposals d (pack A) (List.ofFn b) = enumerate d (pack (boxA A)) (List.ofFn (boxB b d C)) := by
    change enumerate _ _ _ = _
    rw [mats,rhs]
  rw [eq]
  constructor
  · intro y hy
    obtain ⟨x,hx,l⟩ := (listed_iff _ _ _).mp hy
    have f := ((box_spec A b C (coords x)).mp (list_feasible _ _ hx)).1
    refine ⟨x,l,fun i => ?_⟩
    have hh := f i
    change coords (A i) ⬝ᵥ coords x ≤ (b i:ℝ) at hh
    rw [←cast_dot] at hh
    exact_mod_cast hh
  · intro feasible
    have hbound := bound_ge (List.ofFn b ++ (pack A).flatten)
    have good (q : ℚ) (mem : q ∈ List.ofFn b ++ (pack A).flatten) : ProjectionSize.heightOK B q := by
      have h := hbound.2 q mem
      change q.num.natAbs ≤ B ∧ q.den ≤ B
      dsimp [B,dataBound,digitBound] at h ⊢
      omega
    have hA (i : Fin m) (j : Fin d) := good (A i j) (List.mem_append_right _ (List.mem_flatten.mpr
      ⟨List.ofFn (A i),List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩))
    have hb (i : Fin m) := good (b i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    have ok := LP_complete A b B hbound.1 hA hb feasible
    obtain ⟨v,ov⟩ := Option.isSome_iff_exists.mp ok
    have member := List.mem_of_find?_eq_some ov
    obtain ⟨k,_,kq⟩ := List.mem_map.mp member
    intro none
    have m : List.ofFn v ∈ enumerate d (pack (boxA A)) (List.ofFn (boxB b d C)) := by
      apply (listed_iff _ _ _).mpr
      refine ⟨v,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k,all_rows k,kq⟩,?_⟩,rfl⟩
      apply decide_eq_true
      exact boundedLP_sound _ _ v ov
    simpa [none] using m

end ConstrSOSP.Supplement.FixedStep.NativeVertex



namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Matrix Quadratic

def negative (xs : List ℚ) := xs.map Neg.neg
def negRows (xs : Rows) := xs.map negative

def system (d k : ℕ) (A : Rows) (b : List ℚ) (H : Rows) (c : List ℚ) (sel : List ℕ) : Rows × List ℚ :=
  let old := A.map (fun r => r ++ List.replicate k 0)
  let top := List.ofFn fun i : Fin d =>
    List.ofFn (fun j : Fin d => entries H i j + entries H j i) ++
    List.ofFn (fun j : Fin k => -(entries A (rowID sel j) i))
  let bot := List.ofFn fun i : Fin k =>
    List.ofFn (fun j : Fin d => entries A (rowID sel i) j) ++ List.replicate k 0
  let eqs := top ++ bot
  let rhs := negative c ++ List.ofFn (fun i : Fin k => vec b (rowID sel i))
  (old ++ (eqs ++ negRows eqs),b ++ (rhs ++ negative rhs))

variable {α : Type} [Coding α]
private theorem appendQ {β : Type} [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x ++ g x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair hf hg)
private theorem plus {f g : α → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x + g x) := Automatic.Poly.comp Automatic.Poly.rat_add (Automatic.Poly.pair hf hg)
private theorem times {f g : α → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x * g x) := Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair hf hg)

private theorem negP : Automatic.Poly negative :=
  Automatic.Poly.list_map (Automatic.Poly.comp Automatic.Poly.rat_neg Automatic.Poly.snd) Automatic.Poly.identity

private theorem negRowsP : Automatic.Poly negRows :=
  Automatic.Poly.list_map (Automatic.Poly.comp negP Automatic.Poly.snd) Automatic.Poly.identity

theorem systemP (d k : ℕ) {a H : α → Rows} {b c : α → List ℚ} {sel : α → List ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hH : Automatic.Poly H)
    (hc : Automatic.Poly c) (hs : Automatic.Poly sel) :
    Automatic.Poly (fun x => system d k (a x) (b x) (H x) (c x) (sel x)) := by
  let idx := fun (x : α) (i : ℕ) => rowID (sel x) i
  have hi (j : ℕ) : Automatic.Poly (fun x => idx x j) := Automatic.Poly.list_getD_comp 0 hs (Automatic.Poly.const _)
  let eqs := fun x =>
    (List.ofFn fun i : Fin d => List.ofFn (fun j : Fin d => entries (H x) i j + entries (H x) j i) ++
      List.ofFn (fun j : Fin k => -entries (a x) (idx x j) i)) ++
    List.ofFn (fun i : Fin k => List.ofFn (fun j : Fin d => entries (a x) (idx x i) j) ++ List.replicate k 0)
  have heqs : Automatic.Poly eqs := by
    apply appendQ
    · apply tupleP; intro i; apply appendQ
      · apply tupleP; intro j
        exact plus (entryP hH (Automatic.Poly.const _) (Automatic.Poly.const _)) (entryP hH (Automatic.Poly.const _) (Automatic.Poly.const _))
      · apply tupleP; intro j
        exact Automatic.Poly.comp Automatic.Poly.rat_neg (entryP ha (hi _) (Automatic.Poly.const _))
    · apply tupleP; intro i; apply appendQ _ (Automatic.Poly.const _)
      apply tupleP; intro j
      exact entryP ha (hi _) (Automatic.Poly.const _)
  let rhs := fun x => negative (c x) ++ List.ofFn (fun i : Fin k => vec (b x) (idx x i))
  have hr : Automatic.Poly rhs := by
    apply appendQ (Automatic.Poly.comp negP hc)
    apply tupleP; intro i
    exact Automatic.Poly.list_getD_comp 0 hb (hi _)
  apply Automatic.Poly.pair
  · apply appendQ _ (appendQ heqs (Automatic.Poly.comp negRowsP heqs))
    exact Automatic.Poly.list_map (appendQ Automatic.Poly.snd (Automatic.Poly.const _)) ha
  · exact appendQ hb (appendQ hr (Automatic.Poly.comp negP hr))

def options (d : ℕ) (A : Rows) (b : List ℚ) (H : Rows) (c : List ℚ) : Rows :=
  (List.ofFn fun k : Fin (d+1) => (selections k (List.range A.length)).flatMap fun s =>
    let p := system d k A b H c s
    (proposals (d+k) p.1 p.2).map fun w => List.ofFn (fun i : Fin d => vec w i)).flatten

theorem optionsP [Inhabited α] (d : ℕ) {a H : α → Rows} {b c : α → List ℚ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hH : Automatic.Poly H) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => options d (a x) (b x) (H x) (c x)) := by
  unfold options
  apply flattenP
  apply tupleP
  intro k
  have hr : Automatic.Poly (fun x => List.range (a x).length) := Automatic.Poly.comp (f := fun l : Rows => List.range l.length) Automatic.Poly.list_indices ha
  apply Automatic.Poly.list_flatMap _ (Automatic.Poly.comp (f := selections k) (selectionsP k) hr)
  have hs := systemP d k (Automatic.Poly.comp ha Automatic.Poly.fst) (Automatic.Poly.comp hb Automatic.Poly.fst)
    (Automatic.Poly.comp hH Automatic.Poly.fst) (Automatic.Poly.comp hc Automatic.Poly.fst) (Automatic.Poly.snd (α := α) (β := List ℕ))
  apply Automatic.Poly.list_map _ (Automatic.Poly.comp (proposalsP _) hs)
  apply tupleP
  intro j
  exact Automatic.Poly.list_getD_comp 0 Automatic.Poly.snd (Automatic.Poly.const _)

def score (d : ℕ) (H : Rows) (c y : List ℚ) : ℚ :=
  (∑ i : Fin d, vec c i * vec y i) + ∑ i : Fin d, vec y i * ∑ j : Fin d, entries H i j * vec y j

theorem scoreP (d : ℕ) {H : α → Rows} {c y : α → List ℚ} (hH : Automatic.Poly H)
    (hc : Automatic.Poly c) (hy : Automatic.Poly y) : Automatic.Poly (fun x => score d (H x) (c x) (y x)) := by
  unfold score
  have v (j : ℕ) : Automatic.Poly (fun x => vec (y x) j) := Automatic.Poly.list_getD_comp 0 hy (Automatic.Poly.const _)
  apply plus
  · apply sumP; intro i; exact times (Automatic.Poly.list_getD_comp 0 hc (Automatic.Poly.const _)) (v i)
  · apply sumP; intro i; apply times (v i); apply sumP; intro j
    exact times (entryP hH (Automatic.Poly.const _) (Automatic.Poly.const _)) (v j)

def best (d : ℕ) (H : Rows) (c : List ℚ) (ys : Rows) : List ℚ :=
  (ys.filter fun u => (ys.filter fun y => decide (score d H c y < score d H c u)).isEmpty).head?.getD []

theorem bestP [Inhabited α] (d : ℕ) {H ys : α → Rows} {c : α → List ℚ}
    (hH : Automatic.Poly H) (hs : Automatic.Poly ys) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => best d (H x) (c x) (ys x)) := by
  unfold best
  apply Automatic.Poly.comp (Automatic.Poly.list_head [])
  apply Automatic.Poly.list_filter _ hs
  apply Automatic.Poly.comp Automatic.Poly.list_empty
  apply Automatic.Poly.list_filter _ (Automatic.Poly.comp hs Automatic.Poly.fst)
  apply Automatic.Poly.rat_lt_comp
  · exact scoreP d (Automatic.Poly.comp hH (by fun_prop)) (Automatic.Poly.comp hc (by fun_prop)) Automatic.Poly.snd
  · exact scoreP d (Automatic.Poly.comp hH (by fun_prop)) (Automatic.Poly.comp hc (by fun_prop)) (by fun_prop)

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Matrix Quadratic

private theorem neg_repr {m : ℕ} (q : Vec m) : negative (List.ofFn q) = List.ofFn (-q) := by
  exact (List.ofFn_comp' q Neg.neg).symm

private theorem pack_neg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    negRows (pack A) = pack (fun i => -(A i)) := by
  simp only [negRows,pack,←List.ofFn_comp',neg_repr]

private theorem pad_repr {m d : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin d) ℚ) :
    (pack A).map (fun r => r ++ List.replicate k 0) = pack (fun i => Fin.append (A i) (0 : Vec k)) := by
  simp only [pack,←List.ofFn_comp',List.ofFn_fin_append,Pi.zero_def,List.ofFn_const]

theorem system_correct {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d) (s : Fin k → Fin m) :
    system d k (pack A) (List.ofFn b) (pack H) (List.ofFn c) (indices s) =
      (pack (activeA A H s),List.ofFn (activeB b c s)) := by
  let top := fun i : Fin d => Fin.append ((H+Hᵀ) i) (fun j : Fin k => -A (s j) i)
  let bot := fun i : Fin k => Fin.append (A (s i)) (0 : Vec k)
  let eqs : Matrix (Fin (d+k)) (Fin (d+k)) ℚ := Fin.append top bot
  have ids (i : Fin k) : rowID (indices s) i = (s i:ℕ) := by simp [rowID,indices]
  have top_repr :
      (List.ofFn fun i : Fin d => List.ofFn (fun j => H i j + H j i) ++
        List.ofFn (fun j : Fin k => -A (s j) i)) = pack top := by
    simp only [top,pack,List.ofFn_fin_append]
    rfl
  have bot_repr : (List.ofFn fun i : Fin k => List.ofFn (A (s i)) ++ List.replicate k 0) = pack bot := by
    simp only [bot,pack,List.ofFn_fin_append,Pi.zero_def,List.ofFn_const]
  have block : pack top ++ pack bot = pack eqs := (pack_append top bot).symm
  let rhs := Fin.append (-c) (b ∘ s)
  have rhs_repr : negative (List.ofFn c) ++ List.ofFn (fun i => b (s i)) = List.ofFn rhs := by
    simp only [rhs,List.ofFn_fin_append,neg_repr,Function.comp_def]
  unfold system
  simp only [ids,get_entry,get_vec,top_repr,bot_repr,block,pack_neg,pad_repr,rhs_repr,neg_repr]
  apply Prod.ext
  · simp only [Prod.fst,activeA,pack_append,eqs,top,bot]
  · simp only [Prod.snd,activeB, List.ofFn_fin_append,rhs,Function.comp_def]
    have n : negative (List.ofFn (-c) ++ List.ofFn (fun i => b (s i))) = List.ofFn (-rhs) := by
      change negative (List.ofFn (-c) ++ List.ofFn (b ∘ s)) = _
      rw [←List.ofFn_fin_append,neg_repr]
    rw [n] <;> rfl
theorem native_candidates {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    let ys := options d (pack A) (List.ofFn b) (pack H) (List.ofFn c)
    (∀ y ∈ ys, ∃ u : Vec d, List.ofFn u=y ∧ A *ᵥ u ≤ b) ∧
      ∃ y : Vec d, List.ofFn y ∈ ys ∧
        IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) (coords y) := by
  classical
  constructor
  · intro y hy
    obtain ⟨l,hm,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
    obtain ⟨s,hsel,hv⟩ := List.mem_flatMap.mp hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    have hl : (pack A).length=m := by simp [pack]
    rw [hl] at hsel
    obtain ⟨sel,rfl⟩ := select_decode hsel
    rw [system_correct] at hw
    obtain ⟨w,hweq,feas⟩ := (proposals_spec _ _).1 _ hw
    subst_vars
    let u := w ∘ Fin.castAdd k.val
    let v := w ∘ Fin.natAdd d
    have rwW : Fin.append u v = w := by
      ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [u,v]
    rw [←rwW] at feas
    have hit := (kkt_iff A b H c u sel v).mp feas
    refine ⟨u,?_,hit.1⟩
    apply congrArg List.ofFn; funext i
    exact (get_vec w (Fin.castAdd k.val i)).symm
  · obtain ⟨k,s,ks,_,wit,wm⟩ := certifying_face A b H c hne hbdd
    let j : Fin (d+1) := ⟨k,Nat.lt_succ_of_le ks⟩
    obtain ⟨u,lam,fu,eu,gu⟩ := wit
    have sys := (kkt_iff A b H c u s lam).mpr ⟨fu,fun i => congrFun eu i,gu⟩
    have nn := (proposals_spec (activeA A H s) (activeB b c s)).2 ⟨Fin.append u lam,sys⟩
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nn
    obtain ⟨z,rz,fs⟩ := (proposals_spec _ _).1 _ hw
    let y := z ∘ Fin.castAdd k
    let v := z ∘ Fin.natAdd d
    have comb : Fin.append y v=z := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [y,v]
    rw [←comb] at fs
    obtain ⟨fy,eys,gr⟩ := (kkt_iff A b H c y s v).mp fs
    refine ⟨y,?_,wm y v ⟨fy,funext eys,gr⟩⟩
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨indices s,by simpa [pack,j] using select_present s,?_⟩
    rw [system_correct]
    refine List.mem_map.mpr ⟨w,hw,?_⟩
    rw [←rz]
    apply congrArg List.ofFn; funext i
    exact get_vec z (Fin.castAdd k i)

private theorem score_correct {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) (c y : Vec d) :
    score d (pack H) (List.ofFn c) (List.ofFn y) = qvalue H c y := by
  simp only [score,get_entry,get_vec]
  rfl

def minimize (d : ℕ) (A : Rows) (b : List ℚ) (H : Rows) (c : List ℚ) : List ℚ :=
  best d H c (options d A b H c)

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
theorem minimizeP {α : Type} [Coding α] [Inhabited α] (d : ℕ) {a H : α → Rows} {b c : α → List ℚ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hH : Automatic.Poly H) (hc : Automatic.Poly c) :
    Automatic.Poly (fun t => minimize d (a t) (b t) (H t) (c t)) :=
  bestP d hH (optionsP d ha hb hH hc) hc

theorem minimize_correct {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (H : Matrix (Fin d) (Fin d) ℚ) (c : Vec d)
    (hne : (Poly (fun i => coords (A i)) (coords b)).Nonempty)
    (hbdd : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    ∃ y : Vec d, minimize d (pack A) (List.ofFn b) (pack H) (List.ofFn c) = List.ofFn y ∧
      A *ᵥ y ≤ b ∧ IsMinOn (value (liftMat H) (coords c)) (Poly (fun i => coords (A i)) (coords b)) (coords y) := by
  let ys := options d (pack A) (List.ofFn b) (pack H) (List.ofFn c)
  let f := score d (pack H) (List.ofFn c)
  let good := fun u => (ys.filter fun v => decide (f v < f u)).isEmpty
  have test (u) : good u=true ↔ ∀ v ∈ ys, f u ≤ f v := by
    simp [good,List.filter_eq_nil_iff]
  obtain ⟨sound,z,mem,low⟩ := native_candidates A b H c hne hbdd
  have goodZ : good (List.ofFn z) = true := by
    apply (test _).mpr
    intro v hv
    obtain ⟨y,rfl,feas⟩ := sound v hv
    have hy : coords y ∈ Poly (fun i => coords (A i)) (coords b) := by
      intro i
      change coords (A i) ⬝ᵥ coords y ≤ (b i:ℝ)
      rw [←cast_dot]; exact_mod_cast feas i
    have bound : value (liftMat H) (coords c) (coords z) ≤ value (liftMat H) (coords c) (coords y) := low hy
    rw [←cast_qvalue,←cast_qvalue] at bound
    simpa only [f,score_correct] using (show qvalue H c z ≤ qvalue H c y by exact_mod_cast bound)
  have inside : List.ofFn z ∈ ys.filter good := List.mem_filter.mpr ⟨mem,goodZ⟩
  cases eq : ys.filter good with
  | nil => simp [eq] at inside
  | cons u us =>
    have hu : u ∈ ys.filter good := by rw [eq]; exact List.mem_cons_self
    obtain ⟨hu,gu⟩ := List.mem_filter.mp hu
    obtain ⟨y,rfl,fy⟩ := sound _ hu
    have v := (test _).mp gu _ mem
    simp only [f,score_correct] at v
    have vr : ((qvalue H c y : ℚ):ℝ) ≤ ((qvalue H c z : ℚ):ℝ) := by exact_mod_cast v
    rw [cast_qvalue,cast_qvalue] at vr
    refine ⟨y,?_,fy,fun w hw => vr.trans (low hw)⟩
    change (ys.filter good).head?.getD [] = _
    simp [eq]
end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Quadratic Matrix OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def meshR (d : ℕ) (A : Rows) (b : List ℚ) : ℚ := dataBound (enumerate d A b) []
def meshD (d : ℕ) (R : ℚ) : ℚ := 1+2*d*R
def meshM (L L1 L2 : ℚ) := max 1 (max L (max L1 L2))
def meshE (eg eh : ℚ) := min 1 (min eg eh)
def meshAlpha (e M D : ℚ) := e/(M*D^3)
def meshDelta (d : ℕ) (a e M : ℚ) := a^2*e/(12*M*(d+1))

theorem meshR_pos (d : ℕ) (A : Rows) (b : List ℚ) : 1 ≤ meshR d A b := by
  change (1:ℚ) ≤ (dataBound (enumerate d A b) []:ℕ)
  exact_mod_cast (bound_ge ([] ++ (enumerate d A b).flatten)).1

theorem meshR_ge {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (bounded : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b)))
    (x : RVec d) (hx : x ∈ Poly (fun i => coords (A i)) (coords b)) (i : Fin d) :
    |x i| ≤ (meshR d (pack A) (List.ofFn b):ℝ) := by
  let V := enumerate d (pack A) (List.ofFn b)
  let R := meshR d (pack A) (List.ofFn b)
  have bound (v : Vec d) (hv : v ∈ vertices A b) : |(v i:ℝ)| ≤ (R:ℝ) := by
    have inside : List.ofFn v ∈ V := (listed_iff _ _ _).mpr ⟨v,hv,rfl⟩
    have coord : v i ∈ ([] : List ℚ) ++ V.flatten := List.mem_append_right _ (List.mem_flatten.mpr
      ⟨List.ofFn v,inside,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
    have z := (bound_ge ([] ++ V.flatten)).2 _ coord
    have h : ProjectionSize.heightOK (dataBound V []) (v i) := by
      change (v i).num.natAbs ≤ _ ∧ (v i).den ≤ _
      dsimp [digitBound,dataBound] at z ⊢
      omega
    simpa [R,meshR,V] using abs_height h
  obtain ⟨k,v,w,_,hv,hw,sum,ex⟩ := simplex A b x bounded hx
  have coord := congrFun ex i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at coord
  rw [←coord]
  calc
    _ ≤ ∑ j, |w j * coords (v j) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * (R:ℝ) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul,abs_of_nonneg (hw j).le]
      exact mul_le_mul_of_nonneg_left (bound _ (hv j)) (hw j).le
    _ = _ := by rw [←Finset.sum_mul,sum,one_mul]

theorem mesh_params {d : ℕ} (I : Instance d) (eg : 0<I.εG) (eh : 0<I.εH)
    (bounded : Bornology.IsBounded I.X) :
    ∃ P : Params I, let R := meshR d (pack I.A) (List.ofFn I.b)
      let M := meshM I.L I.L1 I.L2
      let e := meshE I.εG I.εH
      let D := meshD d R
      let a := meshAlpha e M D
      P.R=R ∧ P.α=a ∧ P.δ=meshDelta d a e M ∧ P.e=(e:ℝ) ∧ P.M=(M:ℝ) ∧ P.D=(D:ℝ) := by
  let R := meshR d (pack I.A) (List.ofFn I.b)
  let M := meshM I.L I.L1 I.L2
  let e := meshE I.εG I.εH
  let D := meshD d R
  let a := meshAlpha e M D
  let delta := meshDelta d a e M
  have r1 : 1≤R := meshR_pos _ _ _
  have M1 : 1≤M := le_max_left _ _
  have m0 : 0<M := zero_lt_one.trans_le M1
  have e0 : 0<e := lt_min zero_lt_one (lt_min eg eh)
  have e1 : e≤1 := min_le_left _ _
  have r0 : 0≤R := zero_le_one.trans r1
  have D1 : 1≤D := by dsimp [D,meshD]; linarith [mul_nonneg (Nat.cast_nonneg d : (0:ℚ)≤d) r0]
  have D0 : 0<D := zero_lt_one.trans_le D1
  have bot : 1≤M*D^3 := one_le_mul_of_one_le_of_one_le M1 (one_le_pow₀ D1)
  have a0 : 0<a := div_pos e0 (by positivity : 0<M*D^3)
  have a1 : a≤1 := (div_le_one (by positivity : 0<M*D^3)).mpr (e1.trans bot)
  have da : 0<delta := by dsimp [delta,meshDelta]; positivity
  have sa : a*M*D^3=e := by dsimp [a,meshAlpha]; field_simp
  have sb : M*(d:ℚ)*delta ≤ (a^2*e/3)/4 := by
    change M * d * (a^2*e/(12*M*(d+1))) ≤ _
    have dn : 0 < (d:ℚ)+1 := by positivity
    field_simp
    nlinarith [mul_nonneg (sq_nonneg a) e0.le]
  have rad := meshR_ge I.A I.b bounded
  refine ⟨⟨R,delta,a,e,M,D,da,?_,?_,by exact_mod_cast D1,by exact_mod_cast e0,?_,?_,
    by exact_mod_cast m0,?_,?_,?_,by exact_mod_cast a0,by exact_mod_cast a1,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro x hx i
    exact_mod_cast rad (coords x) hx i
  · intro x hx y hy
    have bd (i : Fin d) : |(x-y) i| ≤ 2*(R:ℝ) :=
      (abs_sub _ _).trans (by linarith [rad x hx i,rad y hy i])
    calc
      ApproxVI.euclNorm (x-y) ≤ ∑ i, |(x-y) i| := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _),?_⟩
        simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i => |(x-y) i|) (fun _ _ => abs_nonneg _)
      _ ≤ ∑ _i : Fin d, 2*(R:ℝ) := Finset.sum_le_sum fun i _ => bd i
      _ ≤ (D:ℝ) := by simp [D,meshD]; ring_nf; linarith
  · exact_mod_cast ((min_le_right _ _).trans (min_le_left I.εG I.εH) : e≤I.εG)
  · exact_mod_cast ((min_le_right _ _).trans (min_le_right I.εG I.εH) : e≤I.εH)
  · exact_mod_cast ((le_max_left I.L _).trans (le_max_right _ _) : I.L≤M)
  · exact_mod_cast ((le_max_left I.L1 I.L2).trans ((le_max_right I.L _).trans (le_max_right _ _)) : I.L1≤M)
  · exact_mod_cast ((le_max_right I.L1 I.L2).trans ((le_max_right I.L _).trans (le_max_right _ _)) : I.L2≤M)
  · exact_mod_cast sa.le
  · exact_mod_cast sb

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {α : Type} [Coding α]

private theorem qmul {u v : α → ℚ} (h : Automatic.Poly u) (g : Automatic.Poly v) :
    Automatic.Poly (fun x => u x*v x) := Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair h g)
private theorem qadd {u v : α → ℚ} (h : Automatic.Poly u) (g : Automatic.Poly v) :
    Automatic.Poly (fun x => u x+v x) := Automatic.Poly.comp Automatic.Poly.rat_add (Automatic.Poly.pair h g)
private theorem qdiv {u v : α → ℚ} (h : Automatic.Poly u) (g : Automatic.Poly v) :
    Automatic.Poly (fun x => u x/v x) := Automatic.Poly.comp Automatic.Poly.rat_div (Automatic.Poly.pair h g)
private theorem qpow {u : α → ℚ} (n : ℕ) (h : Automatic.Poly u) : Automatic.Poly (fun x => (u x)^n) := by
  induction n with
  | zero => simpa using (Automatic.Poly.const (α:=α) (1:ℚ))
  | succ n ih => simpa only [pow_succ] using qmul ih h

private theorem qmin {u v : α → ℚ} (h : Automatic.Poly u) (g : Automatic.Poly v) :
    Automatic.Poly (fun x => min (u x) (v x)) := by
  simpa only [min_def] using Automatic.Poly.ite_prop (Automatic.Poly.rat_le_comp h g) h g
private theorem qmax {u v : α → ℚ} (h : Automatic.Poly u) (g : Automatic.Poly v) :
    Automatic.Poly (fun x => max (u x) (v x)) := by
  simpa only [max_def] using Automatic.Poly.ite_prop (Automatic.Poly.rat_le_comp h g) g h

theorem meshRP (d : ℕ) {A : α → Rows} {b : α → List ℚ} (ha : Automatic.Poly A) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => meshR d (A x) (b x)) :=
  Automatic.Poly.comp (f := fun n : ℕ => (n:ℚ)) Automatic.Poly.rat_ofNat (Automatic.Poly.comp (f := fun p : Rows × List ℚ => dataBound p.1 p.2) dataBoundP
    (Automatic.Poly.pair (Automatic.Poly.comp (f := fun p : Rows × List ℚ => enumerate d p.1 p.2) (enumerateP d) (Automatic.Poly.pair ha hb)) (Automatic.Poly.const [])))

theorem meshDP (d : ℕ) {R : α → ℚ} (h : Automatic.Poly R) : Automatic.Poly (fun x => meshD d (R x)) :=
  qadd (Automatic.Poly.const _) (qmul (Automatic.Poly.const _) h)

theorem meshMP {a b c : α → ℚ} (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => meshM (a x) (b x) (c x)) := qmax (Automatic.Poly.const _) (qmax ha (qmax hb hc))
theorem meshEP {a b : α → ℚ} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => meshE (a x) (b x)) := qmin (Automatic.Poly.const _) (qmin ha hb)

theorem meshAlphaP {e M D : α → ℚ} (he : Automatic.Poly e) (hm : Automatic.Poly M) (hd : Automatic.Poly D) :
    Automatic.Poly (fun x => meshAlpha (e x) (M x) (D x)) := qdiv he (qmul hm (qpow 3 hd))
theorem meshDeltaP (d : ℕ) {a e M : α → ℚ} (ha : Automatic.Poly a) (he : Automatic.Poly e) (hm : Automatic.Poly M) :
    Automatic.Poly (fun x => meshDelta d (a x) (e x) (M x)) :=
  qdiv (qmul (qpow 2 ha) he) (qmul (qmul (Automatic.Poly.const _) hm) (Automatic.Poly.const _))

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {α : Type} [Coding α]

private def edivPositive (z : ℤ) (n : ℕ) : ℤ :=
  if z<0 then -(((z.natAbs-1)/n : ℕ):ℤ)-1 else (z.natAbs/n : ℕ)

private theorem edivPositive_eq (z : ℤ) (n : ℕ) (h : 0<n) :
    edivPositive z n = z/(n:ℤ) := by
  cases n with
  | zero => omega
  | succ n =>
    cases z with
    | ofNat m => simp [edivPositive]
    | negSucc m =>
      simp only [edivPositive,Int.negSucc_lt_zero,if_true,Int.natAbs_negSucc,Nat.succ_sub_one,
        Int.negSucc_ediv_ofNat_succ]
      simp only [Nat.succ_eq_add_one,Int.negSucc_eq] at *
      omega

private theorem edivPositiveP {z : α → ℤ} {n : α → ℕ} (hz : Automatic.Poly z) (hn : Automatic.Poly n) :
    Automatic.Poly (fun a => edivPositive (z a) (n a)) := by
  have za := Automatic.Poly.comp (f := Int.natAbs) (Automatic.Poly.of_program PolyProgram.intAbs) hz
  have body {f : α → ℕ} (hf : Automatic.Poly f) : Automatic.Poly (fun a => ((f a/n a : ℕ):ℤ)) :=
    Automatic.Poly.comp (f:=fun v : ℕ => (v:ℤ)) (Automatic.Poly.of_program PolyProgram.intOfNat)
      (Automatic.Poly.comp (f:=fun u : ℕ × ℕ => u.1/u.2) (Automatic.Poly.of_program PolyProgram.natDiv)
        (Automatic.Poly.pair hf hn))
  have neg {f : α → ℤ} (hf : Automatic.Poly f) : Automatic.Poly (fun a => -f a) :=
    Automatic.Poly.comp (f := Neg.neg) (Automatic.Poly.of_program PolyProgram.intNeg) hf
  apply Automatic.Poly.ite_prop _ _ (body za)
  · exact Automatic.Poly.comp (f:=fun x : ℤ × ℤ => decide (x.1 < x.2)) (Automatic.Poly.of_program PolyProgram.intLT)
      (Automatic.Poly.pair hz (Automatic.Poly.const 0))
  · exact Automatic.Poly.comp (f:=fun x : ℤ × ℤ => x.1-x.2) (Automatic.Poly.of_program PolyProgram.intSub)
      (Automatic.Poly.pair (neg (body (Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair za (Automatic.Poly.const 1))))) (Automatic.Poly.const 1))

theorem ratFloorP {q : α → ℚ} (h : Automatic.Poly q) : Automatic.Poly (fun a => ⌊q a⌋) := by
  have p := edivPositiveP
    (Automatic.Poly.comp (f:=Rat.num) (Automatic.Poly.of_program PolyProgram.ratNum) h)
    (Automatic.Poly.comp (f:=Rat.den) (Automatic.Poly.of_program PolyProgram.ratDen) h)
  simpa only [edivPositive_eq _ _ (Rat.den_pos _),Rat.floor_def'] using p

theorem ratRoundP {q : α → ℚ} (h : Automatic.Poly q) : Automatic.Poly (fun a => round (q a)) := by
  simpa only [round_eq] using ratFloorP (Automatic.Poly.comp Automatic.Poly.rat_add
    (Automatic.Poly.pair h (Automatic.Poly.const (1/2:ℚ))))

theorem ratCeilP {q : α → ℚ} (h : Automatic.Poly q) : Automatic.Poly (fun a => ⌈q a⌉) := by
  simpa only [Int.floor_neg,neg_neg] using (Automatic.Poly.comp (f := Neg.neg)
    (Automatic.Poly.of_program PolyProgram.intNeg) (ratFloorP (Automatic.Poly.comp Automatic.Poly.rat_neg h)))

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def indexList (d : ℕ) (delta : ℚ) (y : List ℚ) : List ℤ := List.ofFn (fun i : Fin d => round (vec y i/delta))
def gridList (d : ℕ) (delta : ℚ) (k : List ℤ) : List ℚ := List.ofFn (fun i : Fin d => delta*(k[i.val]?.getD 0 : ℤ))
def stepList (d : ℕ) (a : ℚ) (x s : List ℚ) : List ℚ := List.ofFn (fun i : Fin d => vec x i + a*vec s i)
def meshBound (R delta : ℚ) : ℤ := ⌈R/delta⌉+1

variable {α : Type} [Coding α]
theorem indexListP (d : ℕ) {delta : α → ℚ} {y : α → List ℚ} (hd : Automatic.Poly delta) (hy : Automatic.Poly y) :
    Automatic.Poly (fun t => indexList d (delta t) (y t)) := by
  apply tupleP
  intro i
  exact ratRoundP (Automatic.Poly.comp Automatic.Poly.rat_div (Automatic.Poly.pair (Automatic.Poly.list_getD_comp 0 hy (Automatic.Poly.const i.val)) hd))

theorem gridListP (d : ℕ) {delta : α → ℚ} {k : α → List ℤ} (hd : Automatic.Poly delta) (hk : Automatic.Poly k) :
    Automatic.Poly (fun t => gridList d (delta t) (k t)) := by
  apply tupleP
  intro i
  exact Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair hd (Automatic.Poly.comp Automatic.Poly.rat_ofInt
    (Automatic.Poly.list_getD_comp 0 hk (Automatic.Poly.const i.val))))

theorem stepListP (d : ℕ) {a : α → ℚ} {x s : α → List ℚ} (ha : Automatic.Poly a) (hx : Automatic.Poly x) (hs : Automatic.Poly s) :
    Automatic.Poly (fun t => stepList d (a t) (x t) (s t)) := by
  apply tupleP
  intro i
  exact Automatic.Poly.comp Automatic.Poly.rat_add (Automatic.Poly.pair (Automatic.Poly.list_getD_comp 0 hx (Automatic.Poly.const i.val))
    (Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair ha (Automatic.Poly.list_getD_comp 0 hs (Automatic.Poly.const i.val)))))

theorem meshBoundP {r delta : α → ℚ} (hr : Automatic.Poly r) (hd : Automatic.Poly delta) :
    Automatic.Poly (fun t => meshBound (r t) (delta t)) :=
  Automatic.Poly.comp (f:=fun p : ℤ × ℤ => p.1+p.2) (Automatic.Poly.of_program PolyProgram.intAdd)
    (Automatic.Poly.pair (ratCeilP (Automatic.Poly.comp Automatic.Poly.rat_div (Automatic.Poly.pair hr hd))) (Automatic.Poly.const 1))

theorem indexList_eq {d : ℕ} (delta : ℚ) (y : Vec d) :
    indexList d delta (List.ofFn y)=List.ofFn (index delta y) := by simp only [indexList,get_vec]; rfl
theorem gridList_eq {d : ℕ} (delta : ℚ) (k : Fin d → ℤ) :
    gridList d delta (List.ofFn k)=List.ofFn (gridpoint delta k) := by simp [gridList]; rfl
theorem stepList_eq {d : ℕ} (a : ℚ) (x s : Vec d) :
    stepList d a (List.ofFn x) (List.ofFn s)=List.ofFn (step x s a) := by simp only [stepList,get_vec]; rfl

end ConstrSOSP.Supplement.FixedStep.NativeVertex


namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Matrix Quadratic OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def shifts (d : ℕ) (A : Rows) (b x : List ℚ) : List ℚ :=
  0 :: (List.range A.length).map (fun i => vec b i - ∑ j : Fin d, entries A i j * vec x j)

def modelPair (d : ℕ) (A : Rows) (b x g : List ℚ) (H : Rows) : List ℚ × List ℚ :=
  let l := shifts d A b x
  (minimize d (g::A) l (pack (0 : Matrix (Fin d) (Fin d) ℚ)) g,
   minimize d (g::A) l H (List.replicate d 0))

variable {α : Type} [Coding α] [Inhabited α]
theorem shiftsP (d : ℕ) {A : α → Rows} {b x : α → List ℚ}
    (ha : Automatic.Poly A) (hb : Automatic.Poly b) (hx : Automatic.Poly x) :
    Automatic.Poly (fun t => shifts d (A t) (b t) (x t)) := by
  have rows : Automatic.Poly (fun t => List.range (A t).length) := Automatic.Poly.comp (f:=fun a : Rows => List.range a.length) Automatic.Poly.list_indices ha
  have sub (u v : α × ℕ → ℚ) (hu : Automatic.Poly u) (hv : Automatic.Poly v) :
      Automatic.Poly (fun t => u t-v t) := Automatic.Poly.comp Automatic.Poly.rat_sub (Automatic.Poly.pair hu hv)
  refine Automatic.Poly.comp (f:=fun p : ℚ × List ℚ => p.1::p.2) Automatic.Poly.list_cons (Automatic.Poly.pair (Automatic.Poly.const (0:ℚ)) (Automatic.Poly.list_map (f:=fun t i => vec (b t) i - ∑ j : Fin d, entries (A t) i j * vec (x t) j) ?_ rows))
  apply sub
  · exact Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hb Automatic.Poly.fst) Automatic.Poly.snd
  · apply sumP; intro j
    exact Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair
      (entryP (Automatic.Poly.comp ha Automatic.Poly.fst) Automatic.Poly.snd (Automatic.Poly.const j.val))
      (Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hx Automatic.Poly.fst) (Automatic.Poly.const j.val)))

theorem modelPairP (d : ℕ) {A H : α → Rows} {b x g : α → List ℚ}
    (ha : Automatic.Poly A) (hb : Automatic.Poly b) (hx : Automatic.Poly x) (hg : Automatic.Poly g) (hh : Automatic.Poly H) :
    Automatic.Poly (fun t => modelPair d (A t) (b t) (x t) (g t) (H t)) := by
  have rows : Automatic.Poly (fun t => g t :: A t) := Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair hg ha)
  exact Automatic.Poly.pair (minimizeP d rows (shiftsP d ha hb hx) (Automatic.Poly.const _) hg)
    (minimizeP d rows (shiftsP d ha hb hx) hh (Automatic.Poly.const _))

theorem model_repr {d : ℕ} (I : Instance d) (x : Vec d) (a : Data d) :
    (List.ofFn a.g :: pack I.A,shifts d (pack I.A) (List.ofFn I.b) (List.ofFn x)) =
      (pack (rows I a),List.ofFn (rhs I x)) := by
  apply Prod.ext
  · simp [pack,rows,List.ofFn_succ]
  · simp only [shifts,pack,List.length_ofFn,rhs,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    congr 1
    apply List.ext_getElem <;> simp [vec,entries,dotProduct]; intro i hi; simp [hi]

theorem modelPair_correct {d : ℕ} (I : Instance d) (x : Vec d) (a : Data d)
    (hx : coords x ∈ I.X) (bounded : Bornology.IsBounded I.X) :
    ∃ u v : Vec d,
      modelPair d (pack I.A) (List.ofFn I.b) (List.ofFn x) (List.ofFn a.g) (pack a.H) =
        (List.ofFn u,List.ofFn v) ∧
      coords x+coords u ∈ I.X ∧ coords x+coords v ∈ I.X ∧ coords a.g ⬝ᵥ coords v ≤ 0 ∧
      (∀ s, coords x+s ∈ I.X → coords a.g ⬝ᵥ coords u ≤ coords a.g ⬝ᵥ s) ∧
      ∀ s, coords x+s ∈ I.X → coords a.g ⬝ᵥ s ≤ 0 →
        coords v ⬝ᵥ (mat a).mulVec (coords v) ≤ s ⬝ᵥ (mat a).mulVec s := by
  let A := rows I a
  let b := rhs I x
  let P := Poly (fun j => coords (A j)) (coords b)
  have zero : (0 : RVec d) ∈ P := (mem_disps I a x 0).mpr (by simpa using hx)
  have pb : Bornology.IsBounded P := by
    obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp bounded
    refine Metric.isBounded_iff.mpr ⟨B,?_⟩
    intro y hy z hz
    simpa using hB ((mem_disps I a x y).mp hy).1 ((mem_disps I a x z).mp hz).1
  obtain ⟨u,eu,fu,lu⟩ := minimize_correct A b 0 a.g ⟨0,zero⟩ pb
  obtain ⟨v,ev,fv,lv⟩ := minimize_correct A b a.H 0 ⟨0,zero⟩ pb
  have realfeas (z : Vec d) (feas : A *ᵥ z ≤ b) : coords z ∈ P := by
    intro i; change coords (A i) ⬝ᵥ coords z ≤ (b i:ℝ); rw [←cast_dot]; exact_mod_cast feas i
  obtain ⟨fux,gu⟩ := (mem_disps I a x _).mp (realfeas u fu)
  obtain ⟨fvx,gv⟩ := (mem_disps I a x _).mp (realfeas v fv)
  have h0 : liftMat (0 : Matrix (Fin d) (Fin d) ℚ) = 0 := by ext; simp [liftMat]
  have hc : coords (0 : Vec d) = 0 := by ext; simp [coords]
  refine ⟨u,v,?_,fux,fvx,gv,?_,?_⟩
  · obtain ⟨eqA,eqb⟩ := Prod.mk.inj (model_repr I x a)
    unfold modelPair
    rw [eqA,eqb]
    apply Prod.ext
    · exact eu
    · simpa only [Pi.zero_def,List.ofFn_const] using ev
  · intro s hs
    by_cases g : coords a.g ⬝ᵥ s ≤ 0
    · simpa only [Set.mem_setOf_eq,value,h0,Matrix.zero_mulVec,dotProduct_zero,add_zero] using
        lu ((mem_disps I a x s).mpr ⟨hs,g⟩)
    · exact gu.trans (le_of_not_ge g)
  · intro s hs g
    simpa only [Set.mem_setOf_eq,value,hc,zero_dotProduct,zero_add] using lv ((mem_disps I a x s).mpr ⟨hs,g⟩)

def direction (d : ℕ) (A : Rows) (b x g : List ℚ) (H : Rows) (e : ℚ) : List ℚ :=
  let uv := modelPair d A b x g H
  if NativeGram.rowDot g uv.1 ≤ -e then uv.1 else uv.2

theorem directionP (d : ℕ) {A H : α → Rows} {b x g : α → List ℚ} {e : α → ℚ}
    (ha : Automatic.Poly A) (hb : Automatic.Poly b) (hx : Automatic.Poly x) (hg : Automatic.Poly g)
    (hh : Automatic.Poly H) (he : Automatic.Poly e) :
    Automatic.Poly (fun t => direction d (A t) (b t) (x t) (g t) (H t) (e t)) := by
  have h := modelPairP d ha hb hx hg hh
  have u := Automatic.Poly.comp Automatic.Poly.fst h
  have v := Automatic.Poly.comp Automatic.Poly.snd h
  exact Automatic.Poly.ite_prop (Automatic.Poly.rat_le_comp (NativeGram.rowDotP hg u) (Automatic.Poly.comp Automatic.Poly.rat_neg he)) u v

theorem direction_correct {d : ℕ} (I : Instance d) (x : Vec d) (a : Data d) (e : ℚ)
    (hx : coords x ∈ I.X) (bounded : Bornology.IsBounded I.X) (eg : e ≤ I.εG) (eh : e ≤ I.εH)
    (bad : ¬IsSOSP2 (fun j => coords (I.A j)) (coords I.b) I.εG I.εH (coords x) (coords a.g) (mat a)) :
    ∃ s : Vec d, direction d (pack I.A) (List.ofFn I.b) (List.ofFn x) (List.ofFn a.g) (pack a.H) e = List.ofFn s ∧
      coords x+coords s ∈ I.X ∧
      (coords a.g ⬝ᵥ coords s ≤ -(e:ℝ) ∨ coords a.g ⬝ᵥ coords s ≤ 0 ∧ coords s ⬝ᵥ (mat a).mulVec (coords s) ≤ -(e:ℝ)) := by
  obtain ⟨u,v,eq,hu,hv,gv,lu,lv⟩ := modelPair_correct I x a hx bounded
  have witness := (classify I x u v a e hx (by exact_mod_cast eg) (by exact_mod_cast eh) lu gv lv).resolve_left bad
  simp only [direction,eq,Prod.fst,Prod.snd,NativeGram.rowDot_vec]
  by_cases check : a.g ⬝ᵥ u ≤ -e
  · exact ⟨u,if_pos check,hu,Or.inl (by rw [←cast_dot]; exact_mod_cast check)⟩
  · refine ⟨v,if_neg check,hv,Or.inr (witness.resolve_left ?_)⟩
    rw [←cast_dot]
    exact_mod_cast check
end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.GridRaw
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.LocalHamiltonian NativeCodec
abbrev Bits := List Bool

def room (d : ℕ) (B : ℤ) : List Unit := (encInt B).flatMap (fun _ => List.replicate d ())
def put (k : List ℤ) : Bits := k.flatMap encInt
def get (d : ℕ) (w : Bits) : List ℤ := (Many.readMany intRead (List.replicate d ()) w).1

theorem roomP (d : ℕ) : Automatic.Poly (room d) := Automatic.Poly.list_flatMap
   (f:=fun (_ : ℤ) (_ : Bool) => List.replicate d ()) (Automatic.Poly.const _) encIntP
theorem putP : Automatic.Poly put := Automatic.Poly.list_flatMap (f:=fun (_ : List ℤ) (z : ℤ) => encInt z)
    (Automatic.Poly.comp encIntP Automatic.Poly.snd) Automatic.Poly.identity
theorem getP (d : ℕ) : Automatic.Poly (get d) :=
  Automatic.Poly.comp (f:=Prod.fst) Automatic.Poly.fst (Automatic.Poly.comp
    (f:=fun p : List Unit × Bits => Many.readMany intRead p.1 p.2) (Many.readManyP intRead intReadP intRead_short)
    (Automatic.Poly.pair (Automatic.Poly.const _) Automatic.Poly.identity))

private theorem int_size (z : ℤ) : (encInt z).length=2*z.natAbs.bits.length+3 := by
  unfold encInt
  split <;> simp [encBin_quote,quote_length] <;> omega
theorem list_bound {B : ℤ} {k : List ℤ} (h : ∀ z ∈ k, |z| ≤ B) :
    (k.flatMap encInt).length ≤ k.length*(encInt B).length := by
  induction k with
  | nil => simp
  | cons z k ih =>
    have hh := h z List.mem_cons_self
    have hn : z.natAbs ≤ B.natAbs := by
      have w : (z.natAbs:ℤ) ≤ (B.natAbs:ℤ) := by simpa using hh.trans (le_abs_self B)
      exact_mod_cast w
    have bits : z.natAbs.bits.length ≤ B.natAbs.bits.length := by
      simpa only [←Nat.size_eq_bits_len] using Nat.size_le_size hn
    have lo := ih (fun w hw => h _ (List.mem_cons_of_mem _ hw))
    simp only [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul]
    linarith [show (encInt z).length≤(encInt B).length by rw [int_size,int_size]; omega]

theorem put_width (d : ℕ) (B : ℤ) (k : List ℤ) (len : k.length=d) (h : ∀ z ∈ k, |z| ≤ B) :
    (put k).length ≤ (room d B).length := by
  have hb := list_bound h
  simpa [put,room,List.length_flatMap,len,Nat.mul_comm] using hb

theorem roundtrip (d : ℕ) (k : List ℤ) (len : k.length=d) : get d (put k) = k := by
  have hh := Many.readMany_enc intRead encInt intRead_enc k [] (List.replicate d ()) (by simpa using len.symm)
  simpa [get,put] using congrArg Prod.fst hh

theorem get_length (d : ℕ) (w : Bits) : (get d w).length=d := by simp [get,Many.readMany]

end ConstrSOSP.Supplement.FixedStep.GridRaw
namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Matrix Quadratic OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def tentative (d : ℕ) (A : Rows) (b x g : List ℚ) (H : Rows) (e a : ℚ) : List ℚ :=
  stepList d a x (direction d A b x g H e)

def neighborWord (d : ℕ) (delta : ℚ) (y : List ℚ) : List Bool :=
  GridRaw.put (indexList d delta y)

theorem tentativeP {α : Type} [Coding α] [Inhabited α] (d : ℕ) {A H : α → Rows} {b x g : α → List ℚ}
    {e a : α → ℚ} (hA : Automatic.Poly A) (hb : Automatic.Poly b) (hx : Automatic.Poly x)
    (hg : Automatic.Poly g) (hH : Automatic.Poly H) (he : Automatic.Poly e) (ha : Automatic.Poly a) :
    Automatic.Poly (fun t => tentative d (A t) (b t) (x t) (g t) (H t) (e t) (a t)) :=
  stepListP d ha hx (directionP d hA hb hx hg hH he)

theorem neighborWordP {α : Type} [Coding α] (d : ℕ) {delta : α → ℚ} {y : α → List ℚ}
    (hd : Automatic.Poly delta) (hy : Automatic.Poly y) :
    Automatic.Poly (fun t => neighborWord d (delta t) (y t)) :=
  Automatic.Poly.comp (f:=GridRaw.put) GridRaw.putP (indexListP d hd hy)

theorem step_certificate {d K : ℕ} (I : Instance d) (P : Params I) (e : ℚ) (ep : (e:ℝ)=P.e)
    (x : Vec d) (a : Data d) (hx : coords x ∈ I.X) (ex : I.eval K x a) (hL : 0<I.L)
    (bounded : Bornology.IsBounded I.X) :
    (FixedDimSosp2 d K).answer I.word (pointWord x) ∨
    ∃ y : Vec d, ∃ j : Fin d → ℤ,
      tentative d (pack I.A) (List.ofFn I.b) (List.ofFn x) (List.ofFn a.g) (pack a.H) e P.α = List.ofFn y ∧
      coords y ∈ I.X ∧
      neighborWord d P.δ (List.ofFn y) = GridRaw.put (List.ofFn j) ∧
      (GridRaw.put (List.ofFn j)).length ≤ (GridRaw.room d (meshBound P.R P.δ)).length ∧
      (∀ z : Vec d, coords z ∈ I.X →
        ApproxVI.euclNorm (coords (gridpoint P.δ j)-coords z) ≤ ApproxVI.euclNorm (coords y-coords (gridpoint P.δ j)) →
        ∀ b c : Data d, I.eval K y b → I.eval K z c →
        (FixedDimSosp2 d K).answer I.word (pairWord x y) ∨ (FixedDimSosp2 d K).answer I.word (pairWord y z) ∨ c.f<a.f) := by
  by_cases ok : IsSOSP2 (fun i => coords (I.A i)) (coords I.b) I.εG I.εH (coords x) (coords a.g) (mat a)
  · exact Or.inl (point_correct I x a ex ok)
  right
  have ge : e ≤ I.εG := by exact_mod_cast ep.trans_le P.eG
  have he : e ≤ I.εH := by exact_mod_cast ep.trans_le P.eH
  obtain ⟨s,rep,hs,low⟩ := direction_correct I x a e hx bounded ge he ok
  let y := step x s P.α
  let j := index P.δ y
  have hy : coords y ∈ I.X := by
    dsimp [y]; rw [cast_step]; exact step_feasible hx hs ⟨P.alphaPos.le,P.alphaOne⟩
  refine ⟨y,j,?_,hy,?_,?_,?_⟩
  · rw [tentative,rep,stepList_eq]
  · rw [neighborWord,indexList_eq]
  · apply GridRaw.put_width _ _ _ List.length_ofFn
    intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    exact index_mem P.δ P.R y P.deltaPos (P.radius y hy) i
  · intro z hz closest b c ey ez
    have loss := projected_round_budget P.δ y z I.L P.M ((P.α:ℝ)^2*P.e/3) P.deltaPos
      (by exact_mod_cast hL.le) P.fLip P.roundBound closest
    have len : ApproxVI.euclNorm (coords s) ≤ P.D := by simpa using P.diameter _ hs _ hx
    rw [ep] at low
    exact nonterminal I x s z a b c P.e P.M P.D P.α hx hs hz ex ey ez P.ePos P.alphaPos P.alphaOne
      P.oneD P.mPos P.gLip P.hLip P.stepBound len low loss

end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.NativeVertex
open Quadratic Matrix OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def closestList (d : ℕ) (A : Rows) (b w : List ℚ) : List ℚ :=
  minimize d A b (pack (1 : Matrix (Fin d) (Fin d) ℚ)) (w.map (fun t => -2*t))

theorem closestListP {α : Type} [Coding α] [Inhabited α] (d : ℕ) {a : α → Rows} {b w : α → List ℚ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hw : Automatic.Poly w) :
    Automatic.Poly (fun t => closestList d (a t) (b t) (w t)) :=
  minimizeP d ha hb (Automatic.Poly.const _) (Automatic.Poly.list_map
    (f:=fun (_ : α) (y : ℚ) => -2*y) (Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1*p.2) Automatic.Poly.rat_mul
      (Automatic.Poly.pair (Automatic.Poly.const (-2:ℚ)) Automatic.Poly.snd)) hw)

private theorem distance_model {d : ℕ} (u : Vec d) (z : RVec d) :
    ApproxVI.euclNorm (coords u-z)^2 =
      value (liftMat (1 : Matrix (Fin d) (Fin d) ℚ)) (coords (fun i => -2*u i)) z
      + ∑ i, (coords u i)^2 := by
  have idM : liftMat (1 : Matrix (Fin d) (Fin d) ℚ) = 1 := by ext i j; simp [liftMat,Matrix.one_apply]; split <;> simp_all
  rw [ApproxVI.euclNorm,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),value,idM,Matrix.one_mulVec]
  simp only [dotProduct,←Finset.sum_add_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [coords]
  ring

theorem closestList_correct {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m)
    (w : Vec d) (hne : (Poly (fun j => coords (A j)) (coords b)).Nonempty)
    (hb : Bornology.IsBounded (Poly (fun j => coords (A j)) (coords b))) :
    ∃ z : Vec d, closestList d (pack A) (List.ofFn b) (List.ofFn w)=List.ofFn z ∧
      coords z ∈ Poly (fun j => coords (A j)) (coords b) ∧
      ∀ y ∈ Poly (fun j => coords (A j)) (coords b),
        ApproxVI.euclNorm (coords w - coords z) ≤ ApproxVI.euclNorm (y - coords w) := by
  obtain ⟨z,eq,fs,low⟩ := minimize_correct A b 1 (fun i => -2*w i) hne hb
  refine ⟨z,?_,?_,?_⟩
  · simpa only [closestList,←List.ofFn_comp'] using eq
  · intro i
    change coords (A i) ⬝ᵥ coords z ≤ (b i:ℝ)
    rw [←cast_dot]; exact_mod_cast fs i
  · intro y hy
    have sy : ApproxVI.euclNorm (y-coords w) = ApproxVI.euclNorm (coords w-y) := by
      unfold ApproxVI.euclNorm
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]; ring
    rw [sy]
    have bound := low hy
    simp only [Set.mem_setOf_eq] at bound
    have l := distance_model w (coords z)
    have r := distance_model w y
    have p : 0 ≤ ApproxVI.euclNorm (coords w-y) := Real.sqrt_nonneg _
    nlinarith

def position (d : ℕ) (A : Rows) (b : List ℚ) (delta : ℚ) (w : List Bool) : List ℚ :=
  closestList d A b (gridList d delta (GridRaw.get d w))

theorem positionP {α : Type} [Coding α] [Inhabited α] (d : ℕ) {a : α → Rows} {b : α → List ℚ}
    {delta : α → ℚ} {w : α → List Bool} (ha : Automatic.Poly a) (hb : Automatic.Poly b)
    (hd : Automatic.Poly delta) (hw : Automatic.Poly w) :
    Automatic.Poly (fun t => position d (a t) (b t) (delta t) (w t)) :=
  closestListP d ha hb (gridListP d hd (Automatic.Poly.comp (f:=GridRaw.get d) (GridRaw.getP d) hw))

theorem position_correct {d : ℕ} (I : Instance d) (delta : ℚ) (w : List Bool)
    (hne : I.X.Nonempty) (hb : Bornology.IsBounded I.X) :
    let k := fun i : Fin d => (GridRaw.get d w)[i.val]?.getD 0
    ∃ z : Vec d, position d (pack I.A) (List.ofFn I.b) delta w=List.ofFn z ∧ coords z ∈ I.X ∧
      ∀ y ∈ I.X, ApproxVI.euclNorm (coords (gridpoint delta k)-coords z) ≤
        ApproxVI.euclNorm (y-coords (gridpoint delta k)) :=
  closestList_correct I.A I.b _ hne hb

theorem position_put {d : ℕ} (I : Instance d) (delta : ℚ) (j : Fin d → ℤ)
    (hne : I.X.Nonempty) (hb : Bornology.IsBounded I.X) :
    ∃ z : Vec d, position d (pack I.A) (List.ofFn I.b) delta (GridRaw.put (List.ofFn j)) = List.ofFn z ∧
      coords z ∈ I.X ∧ ∀ y ∈ I.X, ApproxVI.euclNorm (coords (gridpoint delta j)-coords z) ≤
        ApproxVI.euclNorm (y-coords (gridpoint delta j)) := by
  unfold position
  rw [GridRaw.roundtrip _ _ List.length_ofFn,gridList_eq]
  exact closestList_correct I.A I.b (gridpoint delta j) hne hb
end ConstrSOSP.Supplement.FixedStep.NativeVertex

namespace ConstrSOSP.Supplement.FixedStep.FixedLoop
set_option backward.isDefEq.respectTransparency false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open NativeVertex
abbrev W := List Bool
abbrev Raw := GenWire.Instance
abbrev Input := W × W
def A (p : Raw) : Rows := p.2.1.1.2.2
def b (p : Raw) : List ℚ := p.2.1.2
def oracle (p : Raw) : GenWire.Oracle := p.2.2.2
def r (d : ℕ) (p : Raw) := meshR d (A p) (b p)
def e (p : Raw) := meshE p.1.1 p.1.2
def M (p : Raw) := meshM p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2
def D (d : ℕ) (p : Raw) := meshD d (r d p)
def a (d : ℕ) (p : Raw) := meshAlpha (e p) (M p) (D d p)
def delta (d : ℕ) (p : Raw) := meshDelta d (a d p) (e p) (M p)
def B (d : ℕ) (p : Raw) := meshBound (r d p) (delta d p)
def params (s : W) : Raw := (GenWire.instanceRead s).1
def parsed (t : Input) := params t.1
def point (d : ℕ) (t : Input) := position d (A (parsed t)) (b (parsed t)) (delta d (parsed t)) t.2
def data (d K : ℕ) (t : Input) := GenWire.evalData K (oracle (parsed t)) (point d t)
def cost (d K : ℕ) (t : Input) := (data d K t).1
def mid (d K : ℕ) (t : Input) :=
  tentative d (A (parsed t)) (b (parsed t)) (point d t) (data d K t).2.1 (data d K t).2.2 (e (parsed t)) (a d (parsed t))
def jump (d K : ℕ) (t : Input) := neighborWord d (delta d (parsed t)) (mid d K t)
def payload (d : ℕ) (s : W) := GridRaw.room d (B d (params s))
def one (d : ℕ) (t : Input) := GenWire.answerWrite false (point d t) []
def firstPair (d K : ℕ) (t : Input) := GenWire.answerWrite true (point d t) (mid d K t)
def secondPair (d K : ℕ) (t : Input) := GenWire.answerWrite true (mid d K t) (point d (t.1,jump d K t))
def next (d K : ℕ) (verify : Input → Bool) (t : Input) := if verify (t.1,one d t) then [] else jump d K t
def output (d K : ℕ) (verify : Input → Bool) (t : Input) :=
  if verify (t.1,one d t) then one d t else if verify (t.1,firstPair d K t) then firstPair d K t else secondPair d K t

private theorem AP : Automatic.Poly A := by unfold A; fun_prop
private theorem bP : Automatic.Poly b := by unfold b; fun_prop
private theorem oracleP : Automatic.Poly oracle := by unfold oracle; fun_prop
private theorem rP (d : ℕ) : Automatic.Poly (r d) := meshRP d AP bP
private theorem eP : Automatic.Poly e := meshEP (by fun_prop) (by fun_prop)
private theorem MP : Automatic.Poly M := meshMP (by fun_prop) (by fun_prop) (by fun_prop)
private theorem DP (d : ℕ) : Automatic.Poly (D d) := meshDP d (rP d)
private theorem aP (d : ℕ) : Automatic.Poly (a d) := meshAlphaP eP MP (DP d)
private theorem deltaP (d : ℕ) : Automatic.Poly (delta d) := meshDeltaP d (aP d) eP MP
private theorem BP (d : ℕ) : Automatic.Poly (B d) := meshBoundP (rP d) (deltaP d)
private theorem paramsP : Automatic.Poly params := Automatic.Poly.comp (f:=Prod.fst) Automatic.Poly.fst GenWire.instanceP
private theorem parsedP : Automatic.Poly parsed := Automatic.Poly.comp (f:=params) paramsP Automatic.Poly.fst
theorem pointP (d : ℕ) : Automatic.Poly (point d) :=
  positionP d (Automatic.Poly.comp (f:=A) AP parsedP) (Automatic.Poly.comp (f:=b) bP parsedP)
    (Automatic.Poly.comp (f:=delta d) (deltaP d) parsedP) Automatic.Poly.snd
private theorem dataP (d K : ℕ) : Automatic.Poly (data d K) := GenWire.evalDataP K (Automatic.Poly.comp (f:=oracle) oracleP parsedP) (pointP d)
theorem costP (d K : ℕ) : Automatic.Poly (cost d K) := Automatic.Poly.comp (f:=Prod.fst) Automatic.Poly.fst (dataP d K)
private theorem midP (d K : ℕ) : Automatic.Poly (mid d K) :=
  tentativeP d (Automatic.Poly.comp (f:=A) AP parsedP) (Automatic.Poly.comp (f:=b) bP parsedP) (pointP d)
    (Automatic.Poly.comp (f:=fun z : GenWire.Values => z.2.1) (by fun_prop) (dataP d K)) (Automatic.Poly.comp (f:=fun z : GenWire.Values => z.2.2) (by fun_prop) (dataP d K))
    (Automatic.Poly.comp (f:=e) eP parsedP) (Automatic.Poly.comp (f:=a d) (aP d) parsedP)
private theorem jumpP (d K : ℕ) : Automatic.Poly (jump d K) := neighborWordP d (Automatic.Poly.comp (f:=delta d) (deltaP d) parsedP) (midP d K)
theorem payloadP (d : ℕ) : Automatic.Poly (payload d) := Automatic.Poly.comp (f:=GridRaw.room d) (GridRaw.roomP d) (Automatic.Poly.comp (f:=B d) (BP d) paramsP)
private theorem oneP (d : ℕ) : Automatic.Poly (one d) :=
  GenWire.answerWriteP (Automatic.Poly.const false) (pointP d) (Automatic.Poly.const [])
private theorem firstPairP (d K : ℕ) : Automatic.Poly (firstPair d K) :=
  GenWire.answerWriteP (Automatic.Poly.const true) (pointP d) (midP d K)
private theorem secondPairP (d K : ℕ) : Automatic.Poly (secondPair d K) :=
  GenWire.answerWriteP (Automatic.Poly.const true) (midP d K) (Automatic.Poly.comp (f:=point d) (pointP d) (Automatic.Poly.pair Automatic.Poly.fst (jumpP d K)))
theorem nextP (d K : ℕ) {verify : Input → Bool} (v : Automatic.Poly verify) : Automatic.Poly (next d K verify) :=
  Automatic.Poly.ite (Automatic.Poly.comp v (Automatic.Poly.pair Automatic.Poly.fst (oneP d))) (Automatic.Poly.const []) (jumpP d K)
theorem outputP (d K : ℕ) {verify : Input → Bool} (v : Automatic.Poly verify) : Automatic.Poly (output d K verify) :=
  Automatic.Poly.ite (Automatic.Poly.comp v (Automatic.Poly.pair Automatic.Poly.fst (oneP d))) (oneP d)
    (Automatic.Poly.ite (Automatic.Poly.comp v (Automatic.Poly.pair Automatic.Poly.fst (firstPairP d K))) (firstPairP d K) (secondPairP d K))

end ConstrSOSP.Supplement.FixedStep.FixedLoop

namespace ConstrSOSP.Supplement.FixedStep.FixedLoop
open NativeVertex Matrix
abbrev official (d K : ℕ) := FixedDimSosp2 d K

private def raw {d : ℕ} (I : Instance d) :=
  GenWire.rawData I.εG I.εH I.A I.b I.L I.L1 I.L2 I.T I.cf I.cg I.cH

private theorem parse_word {d : ℕ} (I : Instance d) : params I.word=raw I := by
  have h := GenWire.instance_spec I.εG I.εH I.A I.b I.L I.L1 I.L2 I.T I.cf I.cg I.cH []
  simpa only [params,Instance.word,raw,List.append_nil] using congrArg Prod.fst h

private theorem point_repr {d : ℕ} (I : Instance d) (v : W) : point d (I.word,v)=
    position d (pack I.A) (List.ofFn I.b) (delta d (raw I)) v := by
  simp only [point,parsed,parse_word] <;> rfl

private theorem data_repr {d K : ℕ} (I : Instance d) (v : W) (x : Vec d) (q : Data d)
    (pos : point d (I.word,v)=List.ofFn x) (eval : I.eval K x q) :
    data d K (I.word,v)=(q.f,List.ofFn q.g,pack q.H) := by
  simp only [data,parsed,parse_word,pos]
  exact GenWire.evalData_iff_witness eval

private theorem one_repr {d : ℕ} (I : Instance d) (v : W) (x : Vec d)
    (pos : point d (I.word,v)=List.ofFn x) : one d (I.word,v)=pointWord x := by
  simp only [one,GenWire.answerWrite,pos,GenWire.vectorWrite_ofFn,Bool.false_eq_true,if_false,pointWord]

private theorem pair_repr {d : ℕ} (x y : Vec d) :
    GenWire.answerWrite true (List.ofFn x) (List.ofFn y)=pairWord x y := by
  simp only [GenWire.answerWrite,if_true,GenWire.vectorWrite_ofFn,pairWord]

set_option maxHeartbeats 3000000 in
theorem typed_step {d K : ℕ} (I : Instance d) (eg : 0<I.εG) (eh : 0<I.εH) (hL : 0<I.L)
    (hne : I.X.Nonempty) (bound : Bornology.IsBounded I.X)
    (oracleEval : ∀ x : Vec d, coords x ∈ I.X → ∃ q : Data d, I.eval K x q)
    (verify : Input → Bool) (correct : ∀ w, verify (I.word,w)=true ↔ (official d K).answer I.word w)
    (v : W) : (next d K verify (I.word,v)).length ≤ (payload d I.word).length ∧
      (cost d K (I.word,v) ≤ cost d K (I.word,next d K verify (I.word,v)) →
      (official d K).answer I.word (output d K verify (I.word,v))) := by
  let p := raw I
  obtain ⟨P,hR,ha,hd,he,_,_⟩ := mesh_params I eg eh bound
  change P.R=r d p at hR
  change P.α=a d p at ha
  change P.δ=delta d p at hd
  change P.e=(e p:ℝ) at he
  obtain ⟨x,px,fx,_⟩ := position_correct I (delta d p) v hne bound
  have pointEq := (point_repr I v).trans px
  obtain ⟨q,eq⟩ := oracleEval _ fx
  have dq := data_repr I v x q pointEq eq
  have oneEq := one_repr I v x pointEq
  by_cases flag : verify (I.word,one d (I.word,v))=true
  · simp only [next,output,flag,if_true,List.length_nil,Nat.zero_le,true_and]
    exact fun _ => (correct _).mp flag
  simp only [next,output,flag,Bool.false_eq_true,if_false]
  have no : ¬(official d K).answer I.word (pointWord x) := by
    rw [←oneEq,←correct]
    exact flag
  obtain ⟨y,j,tmp,fy,word,width,post⟩ := (step_certificate I P (e p) he.symm x q fx eq hL bound).resolve_left no
  have midEq : mid d K (I.word,v)=List.ofFn y := by
    simp only [mid,parsed,parse_word,pointEq,dq,Prod.fst,Prod.snd]
    rw [ha] at tmp
    exact tmp
  have jumpEq : jump d K (I.word,v)=GridRaw.put (List.ofFn j) := by
    simp only [jump,parsed,parse_word,midEq]
    rw [hd] at word
    exact word
  constructor
  · rw [hR,hd] at width
    rw [jumpEq,payload,parse_word]
    exact width
  · intro ord
    obtain ⟨z,zrep,fz,near⟩ := position_put I P.δ j hne bound
    have zpos : point d (I.word,jump d K (I.word,v))=List.ofFn z := by
      rw [hd] at zrep
      rw [point_repr,jumpEq]
      exact zrep
    obtain ⟨b,eb⟩ := oracleEval _ fy
    obtain ⟨c,ec⟩ := oracleEval _ fz
    have dz := data_repr I _ z c zpos ec
    have old : cost d K (I.word,v)=q.f := congrArg Prod.fst dq
    have fresh : cost d K (I.word,jump d K (I.word,v))=c.f := congrArg Prod.fst dz
    have money : q.f ≤ c.f := calc
      q.f = cost d K (I.word,v) := old.symm
      _ ≤ cost d K (I.word,jump d K (I.word,v)) := ord
      _ = c.f := fresh
    have admissible : (official d K).answer I.word (pairWord x y) ∨
        (official d K).answer I.word (pairWord y z) :=
      (post z fz (near _ fy) b c eb ec).imp_right (fun branch => branch.resolve_right (not_lt.mpr money))
    have fw : firstPair d K (I.word,v)=pairWord x y := by rw [firstPair,pointEq,midEq,pair_repr]
    have sw : secondPair d K (I.word,v)=pairWord y z := by rw [secondPair,midEq,zpos,pair_repr]
    by_cases pass : verify (I.word,firstPair d K (I.word,v))=true
    · simp only [pass,if_true]; exact (correct _).mp pass
    · simp only [pass,Bool.false_eq_true,if_false,sw]
      exact admissible.resolve_left (fun bad => pass ((correct _).mpr (by simpa only [fw] using bad)))

end ConstrSOSP.Supplement.FixedStep.FixedLoop

namespace ConstrSOSP.Supplement.FixedStep.FixedLoop
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.LocalHamiltonian

theorem valid_step (d K : ℕ) (verify : Input → Bool)
    (correct : ∀ s, (official d K).valid s → ∀ w, verify (s,w)=true ↔ (official d K).answer s w)
    (s : W) (valid : (official d K).valid s) (v : W) :
    (next d K verify (s,v)).length ≤ (payload d s).length ∧
    (cost d K (s,v) ≤ cost d K (s,next d K verify (s,v)) → (official d K).answer s (output d K verify (s,v))) := by
  have check := correct s valid
  obtain ⟨eg,eh,m,d',A,b,L,L1,L2,T,cf,cg,cH,rfl,ep,hp,hL,_,_,rfl,hne,bnd,ev⟩ := valid
  let I : Instance d' := ⟨m,A,b,eg,eh,L,L1,L2,T,cf,cg,cH⟩
  apply typed_step I ep hp hL hne bnd _ verify check v
  intro x hx
  obtain ⟨q,g,H,eq⟩ := ev x hx
  exact ⟨⟨q,g,H⟩,eq⟩

theorem reducing (d K : ℕ) (verify : Input → Bool) (hp : Automatic.Poly verify)
    (correct : ∀ s, (official d K).valid s → ∀ w, verify (s,w)=true ↔ (official d K).answer s w) :
    CardinalMatching.SearchReduces (official d K) LocalOpt := by
  let good := fun s (w : W) => w.length ≤ (payload d s).length
  let repair := fun p : Input => p.2.take (payload d p.1).length
  have clean : Automatic.Poly repair := Many.takeP Automatic.Poly.snd
    (Automatic.Poly.comp Automatic.Poly.list_length (Automatic.Poly.comp (payloadP d) Automatic.Poly.fst))
  let putCost := fun p : Input => encRat (cost d K p)
  have runCost : Automatic.Poly putCost := Automatic.Poly.comp (f:=encRat) NativeCodec.encRatP (costP d K)
  obtain ⟨money,hm,mb⟩ := OutputBudget.bound (payload d) (payloadP d) putCost runCost
  apply BinaryCircuit.of_rational_descent (official d K) good (payload d) money repair (next d K verify)
    (output d K verify) (cost d K) (payloadP d) hm clean (nextP d K hp) (outputP d K hp) (costP d K)
  · intro s _ w
    change (w.take _).length ≤ _
    simp
  · intro s _ w h
    exact List.take_of_length_le h
  · intro s hs w _
    exact (valid_step d K verify correct s hs w).1
  · intro _ _ _ h; exact h
  · intro s _ w hw; exact mb _ _ hw
  · intro s hs w _; exact (valid_step d K verify correct s hs w).2

theorem membership (d K : ℕ) (verify : Input → Bool) (hp : Automatic.Poly verify)
    (correct : ∀ s, (official d K).valid s → ∀ w, verify (s,w)=true ↔ (official d K).answer s w) :
    InPLS (FixedDimSosp2 d K) := by
  refine ⟨?_,reducing d K verify hp correct⟩
  obtain ⟨V,run,spec⟩ := TaggedVerifier.realizes_pair verify hp
  refine ⟨V,run,fun s hs t => ?_⟩
  change V (LocalDescent.tag s t)=[true] ↔ _
  rw [spec s t]
  change [verify (s,t)]=[true] ↔ _
  simpa only [List.cons.injEq,and_true] using correct s hs t
end ConstrSOSP.Supplement.FixedStep.FixedLoop
end

-- RationalProjection
section
namespace ConstrSOSP.Supplement.RationalProjection
open Filter Topology Matrix FixedStep
variable {m d : ℕ}

theorem tangent_stationary (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (v z u : Fin d → ℝ) (hz : IsProj (Poly A b) v z)
    (hu : ∀ j, A j ⬝ᵥ z = b j → A j ⬝ᵥ u = 0) : u ⬝ᵥ (z-v) = 0 := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, z+t • u ∈ Poly A b := by
    apply eventually_all.mpr
    intro j
    by_cases hj : A j ⬝ᵥ z = b j
    · exact Eventually.of_forall fun t => by simp [dotProduct_add,dotProduct_smul,hj,hu j hj]
    · have hlt := lt_of_le_of_ne (hz.1 j) hj
      have lim : Tendsto (fun t : ℝ => A j ⬝ᵥ z+t*(A j ⬝ᵥ u)) (𝓝 0) (𝓝 (A j ⬝ᵥ z)) := by
        simpa using (tendsto_const_nhds (x:=A j ⬝ᵥ z)).add (tendsto_id (x:=𝓝 (0:ℝ)) |>.mul (tendsto_const_nhds (x:=A j ⬝ᵥ u)))
      filter_upwards [lim.eventually_lt_const hlt] with t ht
      simpa [dotProduct_add,dotProduct_smul] using ht.le
  let a := u ⬝ᵥ u
  let b' := u ⬝ᵥ (z-v)
  let c := (z-v) ⬝ᵥ (z-v)
  have hs (w : Fin d → ℝ) : ApproxVI.euclNorm w ^ 2 = w ⬝ᵥ w := by
    rw [ApproxVI.euclNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [dotProduct,pow_two]
  have localMin : IsLocalMin (fun t : ℝ => c + 2*b'*t + a*t^2) 0 := by
    filter_upwards [ev] with t ht
    have h := pow_le_pow_left₀ (show 0 ≤ ApproxVI.euclNorm (z-v) from Real.sqrt_nonneg _) (hz.2 _ ht) 2
    rw [hs,hs, show z+t • u-v = (z-v)+t • u by module] at h
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_comm (z-v) u] at h
    dsimp [a,b',c]
    nlinarith
  have hd : HasDerivAt (fun t : ℝ => c + 2*b'*t + a*t^2) (2*b') 0 := by
    convert! ((hasDerivAt_const (0:ℝ) c).add ((hasDerivAt_id (0:ℝ)).const_mul (2*b'))).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul a) using 1 <;> simp
  exact (mul_eq_zero.mp (localMin.hasDerivAt_eq_zero hd)).resolve_left (by norm_num)




theorem rational_of_projection (A : Fin m → Vec d) (b : Vec m) (v : Vec d) (z : Fin d → ℝ)
    (hz : IsProj (Poly (fun j => coords (A j)) (coords b)) (coords v) z) :
    ∃ w : Vec d, coords w = z := by
  obtain ⟨p,hp,lim⟩ := rational_linear_approx
  obtain ⟨k,hk⟩ := hp.exists
  let w : Vec d := fun i => p k (z i)
  let u := z - coords w
  have tangent (j : Fin m) (hj : coords (A j) ⬝ᵥ z = coords b j) : coords (A j) ⬝ᵥ u = 0 := by
    have eq := congrArg (p k) hj
    change p k (coords (A j) ⬝ᵥ z) = p k (b j) at eq
    rw [FixedStep.row_map,map_rat _ hk] at eq
    have eql : coords (A j) ⬝ᵥ coords w = coords b j := by
      change (∑ i, (A j i:ℝ)*(w i:ℝ)) = (b j:ℝ)
      exact_mod_cast eq
    simp [u,dotProduct_sub,hj,eql]
  let r (n : ℕ) : Vec d := fun i => p n (u i)
  have evzero (n : ℕ) : coords (r n) ⬝ᵥ u = 0 := by
    have ht (j : Fin m) (hj : coords (A j) ⬝ᵥ z = coords b j) : coords (A j) ⬝ᵥ coords (r n) = 0 := by
      have eq := congrArg (p n) (tangent j hj)
      rw [FixedStep.row_map,map_zero] at eq
      change (∑ i, (A j i:ℝ)*(r n i:ℝ)) = 0
      exact_mod_cast eq
    have orth := tangent_stationary _ _ _ _ _ hz ht
    have eq := congrArg (p k) orth
    rw [FixedStep.row_map,map_zero] at eq
    have eq' : (r n) ⬝ᵥ (w-v) = 0 := by
      change (r n) ⬝ᵥ (fun i => p k (z i)-v i) = 0
      simpa only [Pi.sub_apply,map_sub,coords,map_rat _ hk] using eq
    have eqr : coords (r n) ⬝ᵥ (coords w-coords v) = 0 := by
      change (∑ i, (r n i:ℝ)*((w i:ℝ)-(v i:ℝ))) = 0
      exact_mod_cast eq'
    dsimp only [u]
    simp only [dotProduct_sub] at *
    linarith
  have hu : u ⬝ᵥ u = 0 := by
    have lc : Tendsto (fun n => coords (r n) ⬝ᵥ u) atTop (𝓝 (u ⬝ᵥ u)) := by
      apply tendsto_finsetSum
      intro i _
      exact (lim (u i)).mul_const (u i)
    simpa only [evzero] using (tendsto_nhds_unique lc (by simpa only [evzero] using (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))))
  exact ⟨w,(sub_eq_zero.mp (dotProduct_self_eq_zero.mp hu)).symm⟩

end ConstrSOSP.Supplement.RationalProjection
end

-- GenInstanceUnique
section
namespace ConstrSOSP.Supplement.GenWire
open QAlgorithms.LocalHamiltonian CardinalMatching PacingComplexity

theorem eliminate_instance {m d : ℕ} {A : Fin m → Fin d → ℚ} {b : Fin m → ℚ}
    {eg eh L L1 L2 : ℚ} {T : ℕ} {f g H : Bytes}
    {P : (m d : ℕ) → (Fin m → Fin d → ℚ) → (Fin m → ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ →
      ℕ → Bytes → Bytes → Bytes → Prop}
    {m' d' : ℕ} {A' : Fin m' → Fin d' → ℚ} {b' : Fin m' → ℚ}
    {eg' eh' L' L1' L2' : ℚ} {T' : ℕ} {f' g' H' : Bytes}
    (e : encInstGen eg eh m d A b L L1 L2 T f g H = encInstGen eg' eh' m' d' A' b' L' L1' L2' T' f' g' H')
    (h : P m' d' A' b' eg' eh' L' L1' L2' T' f' g' H') :
    P m d A b eg eh L L1 L2 T f g H := by
  obtain eq := congrArg (fun (w : Bytes) => instanceRead (w++[])) e
  simp only [instance_spec,Prod.mk.injEq,rawData,and_true] at eq
  rcases eq with ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl,ha⟩,hb⟩,⟨rfl,rfl,rfl⟩,ht,rfl,rfl,rfl⟩
  have be : b=b' := List.ofFn_injective hb
  have ae : A=A' := by
    have hr := List.ofFn_injective ha
    funext i
    exact List.ofFn_injective (congrFun hr i)
  have te : T=T' := by simpa only [List.length_replicate] using congrArg List.length ht
  simpa only [ae,be,te] using h

end ConstrSOSP.Supplement.GenWire
end

-- GenRelation
section
namespace ConstrSOSP.Supplement.GenWire
open Matrix QAlgorithms.LocalHamiltonian CardinalMatching
open FixedStep (coords)
abbrev Predicate := (m d : ℕ) → (Fin m → Fin d → ℝ) → (Fin m → ℝ) → ℝ → ℝ → ℝ →
    (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → Prop

def pointOK (P : Predicate) {m d : ℕ} (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (e h l : ℚ)
    (x g : Fin d → ℚ) (H : Matrix (Fin d) (Fin d) ℚ) :=
  P m d (fun i => coords (A i)) (coords b) l e h (coords x) (coords g) (ActiveKernel.toReal H)

def Relation (P : Predicate) (K : ℕ) (t : Bytes) (m d : ℕ) (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ)
    (e h L L1 L2 : ℚ) (T : ℕ) (f g H : Bytes) :=
  (∃ x v grad hess, t=false::encRatVec d x ∧ EvalsD d K T f g H x v grad hess ∧
    pointOK P A b e h L1 x grad hess) ∨
  (∃ x y vx vy gx gy hx hy, t=true::(encRatVec d x ++ encRatVec d y) ∧
    coords x ∈ Poly (fun i => coords (A i)) (coords b) ∧ coords y ∈ Poly (fun i => coords (A i)) (coords b) ∧
    EvalsD d K T f g H x vx gx hx ∧ EvalsD d K T f g H y vy gy hy ∧
    Violation L L1 L2 (coords x) vx (coords gx) (ActiveKernel.toReal hx) (coords y) vy (coords gy) (ActiveKernel.toReal hy))

theorem answer_relation (P : Predicate) (K : ℕ) (D : ℕ → Prop) (t : Bytes) {m d : ℕ}
    (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (e h L L1 L2 : ℚ) (T : ℕ) (f g H : Bytes) :
    (GenProblem K D P).answer (encInstGen e h m d A b L L1 L2 T f g H) t ↔
    Relation P K t m d A b e h L L1 L2 T f g H := by
  constructor
  · rintro ⟨e',h',m',d',A',b',L',L1',L2',T',f',g',H',eq,sol⟩
    exact eliminate_instance (P:=Relation P K t) eq sol
  · intro hsol
    exact ⟨e,h,m,d,A,b,L,L1,L2,T,f,g,H,rfl,hsol⟩
end ConstrSOSP.Supplement.GenWire
end

-- GenDomain
section
namespace ConstrSOSP.Supplement.GenWire
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Matrix
open NativeGram (rowDot rowDotP rowDot_vec qrows)
variable {A : Type} [Coding A] [Inhabited A]
def inside (a : Mat) (b x : List ℚ) : Bool :=
  ((List.range a.length).filter (fun i => decide (b[i]?.getD 0 < rowDot (a[i]?.getD []) x))).isEmpty
theorem insideP {a : A → Mat} {b x : A → List ℚ} (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hx : Automatic.Poly x) :
    Automatic.Poly (fun t => inside (a t) (b t) (x t)) := by
  apply Automatic.Poly.comp Automatic.Poly.list_empty
  apply Automatic.Poly.list_filter _ (Automatic.Poly.comp Automatic.Poly.list_indices ha)
  apply Automatic.Poly.rat_lt_comp
  · exact Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hb Automatic.Poly.fst) Automatic.Poly.snd
  · exact rowDotP (Automatic.Poly.list_getD_comp [] (Automatic.Poly.comp ha Automatic.Poly.fst) Automatic.Poly.snd) (Automatic.Poly.comp hx Automatic.Poly.fst)
theorem inside_iff {m d : ℕ} (a : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (x : Fin d → ℚ) :
    inside (matrixRows a) (List.ofFn b) (List.ofFn x)=true ↔
    (fun i => (x i:ℝ)) ∈ Poly (fun i j => (a i j:ℝ)) (fun i => (b i:ℝ)) := by
  simp only [inside,matrixRows,List.length_ofFn,List.isEmpty_iff,List.filter_eq_nil_iff,List.mem_range,decide_eq_true_eq,not_lt]
  constructor
  · intro h i
    have hh := h i i.isLt
    simp [i.isLt,rowDot_vec] at hh
    change (∑ j, (a i j:ℝ)*(x j:ℝ)) ≤ (b i:ℝ)
    exact_mod_cast hh
  · intro h i hi
    have hh := h ⟨i,hi⟩
    change (∑ j, (a ⟨i,hi⟩ j:ℝ)*(x j:ℝ)) ≤ (b ⟨i,hi⟩:ℝ) at hh
    simp [hi,rowDot_vec]
    exact_mod_cast hh
end ConstrSOSP.Supplement.GenWire
end

-- SuppViolationMath
section
namespace ConstrSOSP.Supplement.NativeViolation
open Matrix NativeGram
set_option autoImplicit false
variable {d : ℕ}

def gramTest (b : ℚ) (m : Rect d d ℚ) : Rect d d ℚ := b • (1 : Rect d d ℚ) - m.transpose * m
theorem gramTest_sym (b : ℚ) (m : Rect d d ℚ) : (gramTest b m).IsSymm := by
  simp [gramTest,Matrix.IsSymm]
theorem cast_gram (b : ℚ) (m : Rect d d ℚ) :
    ActiveKernel.toReal (gramTest b m) = (b:ℝ) • (1 : Rect d d ℝ) - (ActiveKernel.toReal m).transpose * ActiveKernel.toReal m := by
  ext i j
  by_cases h : i = j <;> simp [gramTest,ActiveKernel.toReal,Matrix.mul_apply,h]

private theorem dot_square (z : Fin d → ℝ) : z ⬝ᵥ z = ∑ i, z i ^ 2 := by simp [dotProduct,pow_two]
private theorem gram_le (M : Rect d d ℝ) (b : ℝ) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ ((b • (1 : Rect d d ℝ) - M.transpose * M).mulVec v) ↔
      (∑ i, (M.mulVec v i)^2) ≤ b * ∑ i, (v i)^2 := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,←mulVec_mulVec,
      dotProduct_transpose_mulVec,dot_square,dot_square,sub_nonneg]
theorem norm_test (m : Rect d d ℚ) (b : ℚ) (t : ℝ) (ht : 0 ≤ t) (hb : (b:ℝ)=t^2) :
    (ActiveKernel.clear (gramTest b m)).PosSemidef ↔ HighDimProb.QuadraticForms.opNorm (ActiveKernel.toReal m) ≤ t := by
  rw [ActiveKernel.rational_psd _ (gramTest_sym _ _),cast_gram,op_norm_le_iff_quadratic _ ht]
  simp only [gram_le,hb]

def deltaNorm (x y : QVec d) := (y-x) ⬝ᵥ (y-x)
def error1 (x y gx : QVec d) (fx fy : ℚ) := fy - fx - gx ⬝ᵥ (y-x)
def error2 (x y gx : QVec d) (fx fy : ℚ) (Hx : Rect d d ℚ) :=
    error1 x y gx fx fy - 1/2 * ((y-x) ⬝ᵥ Hx.mulVec (y-x))
def arithmetic (L L1 L2 : ℚ) (x : QVec d) (fx : ℚ) (gx : QVec d) (Hx : Rect d d ℚ)
    (y : QVec d) (fy : ℚ) (gy : QVec d) (Hy : Rect d d ℚ) : Prop :=
  let s := deltaNorm x y
  L^2*s < (fx-fy)^2 ∨ L1^2*s < deltaNorm gx gy ∨
  ¬(ActiveKernel.clear (gramTest (L2^2*s) (Hx-Hy))).PosSemidef ∨
  (L1/2)^2*s^2 < (error1 x y gx fx fy)^2 ∨ (L2/6)^2*s^3 < (error2 x y gx fx fy Hx)^2
def rv (x : QVec d) : Fin d → ℝ := fun i => (x i:ℝ)
private theorem norm_sq (x y : QVec d) : ApproxVI.euclNorm (rv x-rv y)^2 = (deltaNorm x y:ℝ) := by
  rw [ApproxVI.euclNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [deltaNorm,dotProduct,Rat.cast_sum,Rat.cast_mul,Pi.sub_apply,rv,Rat.cast_sub]
  apply Finset.sum_congr rfl
  intro i _; ring
private theorem err_one (x y gx : QVec d) (fx fy : ℚ) :
    (error1 x y gx fx fy : ℝ) = fy-fx-(rv gx) ⬝ᵥ (rv y-rv x) := by
  simp [error1,rv,dotProduct]
private theorem err_two (x y gx : QVec d) (fx fy : ℚ) (Hx : Rect d d ℚ) :
    (error2 x y gx fx fy Hx : ℝ) = (fy:ℝ)-fx-(rv gx) ⬝ᵥ (rv y-rv x) -
      1/2 * ((rv y-rv x) ⬝ᵥ (ActiveKernel.toReal Hx).mulVec (rv y-rv x)) := by
  simp [error2,err_one,rv,ActiveKernel.toReal,Matrix.mulVec,dotProduct]
private theorem abs_cmp {a r : ℝ} (ha : 0 ≤ a) : a < |r| ↔ a^2 < r^2 := by
  rw [← sq_abs r]
  exact (sq_lt_sq₀ ha (abs_nonneg _)).symm

theorem arithmetic_correct (L L1 L2 : ℚ) (x : QVec d) (fx : ℚ) (gx : QVec d) (Hx : Rect d d ℚ)
    (y : QVec d) (fy : ℚ) (gy : QVec d) (Hy : Rect d d ℚ)
    (hL : 0 ≤ L) (h1 : 0 ≤ L1) (h2 : 0 ≤ L2) :
    arithmetic L L1 L2 x fx gx Hx y fy gy Hy ↔
      Violation L L1 L2 (rv x) fx (rv gx) (ActiveKernel.toReal Hx) (rv y) fy (rv gy) (ActiveKernel.toReal Hy) := by
  let n := ApproxVI.euclNorm (rv x-rv y)
  let g := ApproxVI.euclNorm (rv gx-rv gy)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hL' : 0 ≤ (L:ℝ) := by exact_mod_cast hL
  have h1' : 0 ≤ (L1:ℝ) := by exact_mod_cast h1
  have h2' : 0 ≤ (L2:ℝ) := by exact_mod_cast h2
  have hnq : n^2 = (deltaNorm x y : ℝ) := norm_sq _ _
  have hgq : g^2 = (deltaNorm gx gy : ℝ) := norm_sq _ _
  have norm := norm_test (Hx-Hy) (L2^2*deltaNorm x y) ((L2:ℝ)*n) (mul_nonneg h2' hn)
    (by push_cast; rw [mul_pow,hnq])
  have diff : ActiveKernel.toReal (Hx-Hy) = ActiveKernel.toReal Hx - ActiveKernel.toReal Hy := by ext i j; simp [ActiveKernel.toReal]
  rw [diff] at norm
  have opIff : (L2:ℝ)*n < HighDimProb.QuadraticForms.opNorm (ActiveKernel.toReal Hx-ActiveKernel.toReal Hy) ↔ ¬(ActiveKernel.clear (gramTest (L2^2*deltaNorm x y) (Hx-Hy))).PosSemidef := by
    rw [norm,not_le]
  dsimp only [arithmetic,Violation]
  change _ ↔ (L:ℝ)*n < _ ∨ (L1:ℝ)*n < g ∨ (L2:ℝ)*n < _ ∨
    (L1:ℝ)/2*n^2 < _ ∨ (L2:ℝ)/6*n^3 < _
  rw [abs_cmp (mul_nonneg hL' hn),← sq_lt_sq₀ (mul_nonneg h1' hn) hg,
    opIff,abs_cmp (by positivity : 0 ≤ (L1:ℝ)/2*n^2),abs_cmp (by positivity : 0 ≤ (L2:ℝ)/6*n^3),
    ← err_two,←err_one]
  have h4 : (n^2)^2 = (deltaNorm x y : ℝ)^2 := by rw [hnq]
  have h6 : (n^3)^2 = (deltaNorm x y : ℝ)^3 := by rw [←hnq]; ring
  simp only [mul_pow,hgq,h6,h4,hnq]
  norm_cast

end ConstrSOSP.Supplement.NativeViolation
end

-- SuppNativeViolation
section
namespace ConstrSOSP.Supplement.NativeViolation
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic NativeGram
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {A : Type} [Coding A]
abbrev V := List ℚ
abbrev M := List V
def get (x : V) (i : ℕ) := x[i]?.getD 0
@[fun_prop] theorem subP {f g : A → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun a => f a-g a) :=
  Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1-p.2) Automatic.Poly.rat_sub (Automatic.Poly.pair hf hg)
@[fun_prop] theorem mulP {f g : A → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun a => f a*g a) :=
  Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1*p.2) Automatic.Poly.rat_mul (Automatic.Poly.pair hf hg)
@[fun_prop] theorem divP {f g : A → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun a => f a/g a) :=
  Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1/p.2) Automatic.Poly.rat_div (Automatic.Poly.pair hf hg)
@[fun_prop] theorem sqP {f : A → ℚ} (hf : Automatic.Poly f) : Automatic.Poly (fun a => (f a)^2) := by
  simpa only [pow_two] using mulP hf hf
@[fun_prop] theorem cubeP {f : A → ℚ} (hf : Automatic.Poly f) : Automatic.Poly (fun a => (f a)^3) := by
  simpa only [pow_succ] using mulP (sqP hf) hf
def subV (x y : V) : V := (List.range x.length).map fun i => get x i - get y i
@[fun_prop] theorem subVP {x y : A → V} (hx : Automatic.Poly x) (hy : Automatic.Poly y) : Automatic.Poly (fun a => subV (x a) (y a)) := by
  apply Automatic.Poly.list_map (f:=fun a i => get (x a) i-get (y a) i) _ (Automatic.Poly.comp (f:=fun v : V => List.range v.length) Automatic.Poly.list_indices hx)
  exact subP (Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hx Automatic.Poly.fst) Automatic.Poly.snd)
    (Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp hy Automatic.Poly.fst) Automatic.Poly.snd)
def subM (x y : M) : M := (List.range x.length).map fun i => subV (x[i]?.getD []) (y[i]?.getD [])
@[fun_prop] theorem subMP {x y : A → M} (hx : Automatic.Poly x) (hy : Automatic.Poly y) : Automatic.Poly (fun a => subM (x a) (y a)) := by
  apply Automatic.Poly.list_map (f:=fun a i => subV ((x a)[i]?.getD []) ((y a)[i]?.getD [])) _ (Automatic.Poly.comp (f:=fun v : M => List.range v.length) Automatic.Poly.list_indices hx)
  exact subVP (Automatic.Poly.list_getD_comp [] (Automatic.Poly.comp hx Automatic.Poly.fst) Automatic.Poly.snd)
    (Automatic.Poly.list_getD_comp [] (Automatic.Poly.comp hy Automatic.Poly.fst) Automatic.Poly.snd)
def mv (h : M) (v : V) := h.map fun r => rowDot r v
@[fun_prop] theorem mvP {h : A → M} {v : A → V} (hh : Automatic.Poly h) (hv : Automatic.Poly v) : Automatic.Poly (fun a => mv (h a) (v a)) :=
  Automatic.Poly.list_map (f:=fun a r => rowDot r (v a)) (rowDotP Automatic.Poly.snd (Automatic.Poly.comp hv Automatic.Poly.fst)) hh
def gramRows (t : ℚ) (h : M) : M :=
  let ds := List.range h.length
  ds.map fun i => ds.map fun j => (if i = j then t else 0) -
    (ds.map fun k => qentry h k i * qentry h k j).sum
@[fun_prop] theorem gramRowsP {t : A → ℚ} {h : A → M} (ht : Automatic.Poly t) (hh : Automatic.Poly h) :
    Automatic.Poly (fun a => gramRows (t a) (h a)) := by
  have inds : Automatic.Poly (fun a => List.range (h a).length) :=
    Automatic.Poly.comp (f:=fun v : M => List.range v.length) Automatic.Poly.list_indices hh
  unfold gramRows
  apply Automatic.Poly.list_map _ inds
  apply Automatic.Poly.list_map _ (Automatic.Poly.comp inds Automatic.Poly.fst)
  apply subP
  · exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp (by fun_prop) Automatic.Poly.snd)
       (Automatic.Poly.comp ht (by fun_prop)) (Automatic.Poly.const 0)
  · apply Automatic.Poly.comp (f:=List.sum) (Automatic.Poly.of_program PolyProgram.ratSum)
    apply Automatic.Poly.list_map _ (Automatic.Poly.comp inds (by fun_prop))
    apply mulP <;> apply qentryP (Automatic.Poly.comp hh (by fun_prop)) Automatic.Poly.snd (by fun_prop)
def residue1 (x y gx : V) (fx fy : ℚ) := fy-fx-rowDot gx (subV y x)
def residue2 (x y gx : V) (fx fy : ℚ) (h : M) := residue1 x y gx fx fy - (1/2)*rowDot (subV y x) (mv h (subV y x))
noncomputable def check (L L1 L2 : ℚ) (x : V) (fx : ℚ) (gx : V) (Hx : M) (y : V) (fy : ℚ) (gy : V) (Hy : M) : Bool :=
  let d := subV y x
  let s := rowDot d d
  let dg := subV gy gx
  decide (L^2*s < (fx-fy)^2) || decide (L1^2*s < rowDot dg dg) ||
  !(pos (clearMatrix (gramRows (L2^2*s) (subM Hx Hy)))) ||
  decide ((L1/2)^2*s^2 < (residue1 x y gx fx fy)^2) ||
  decide ((L2/6)^2*s^3 < (residue2 x y gx fx fy Hx)^2)
@[fun_prop] theorem checkP {L L1 L2 fx fy : A → ℚ} {x y gx gy : A → V} {Hx Hy : A → M}
    (hl : Automatic.Poly L) (h1 : Automatic.Poly L1) (h2 : Automatic.Poly L2)
    (hx : Automatic.Poly x) (hfx : Automatic.Poly fx) (hgx : Automatic.Poly gx) (hHx : Automatic.Poly Hx)
    (hy : Automatic.Poly y) (hfy : Automatic.Poly fy) (hgy : Automatic.Poly gy) (hHy : Automatic.Poly Hy) :
    Automatic.Poly (fun a => check (L a) (L1 a) (L2 a) (x a) (fx a) (gx a) (Hx a) (y a) (fy a) (gy a) (Hy a)) := by
  dsimp only [check,residue1,residue2]
  have dP := subVP hy hx
  have sP := rowDotP dP dP
  have dgP := subVP hgy hgx
  have e1 := subP (subP hfy hfx) (rowDotP hgx dP)
  have e2 := subP e1 (mulP (Automatic.Poly.const (1/2:ℚ)) (rowDotP dP (mvP hHx dP)))
  have p1 := Automatic.Poly.rat_lt_comp (mulP (sqP hl) sP) (sqP (subP hfx hfy))
  have p2 := Automatic.Poly.rat_lt_comp (mulP (sqP h1) sP) (rowDotP dgP dgP)
  have p3 := Automatic.Poly.comp (f:=fun b : Bool => !b) Automatic.Poly.bool_not (Automatic.Poly.comp (f:=pos) posP (Automatic.Poly.comp (f:=clearMatrix) clearMatrixP (gramRowsP (mulP (sqP h2) sP) (subMP hHx hHy))))
  have p4 := Automatic.Poly.rat_lt_comp (mulP (sqP (divP h1 (Automatic.Poly.const 2))) (sqP sP)) (sqP e1)
  have p5 := Automatic.Poly.rat_lt_comp (mulP (sqP (divP h2 (Automatic.Poly.const 6))) (cubeP sP)) (sqP e2)
  have comb {f g : A → Bool} (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun a => f a || g a) :=
    Automatic.Poly.comp (f:=fun p : Bool × Bool => p.1 || p.2) Automatic.Poly.bool_or (Automatic.Poly.pair hf hg)
  exact comb (comb (comb (comb p1 p2) p3) p4) p5
end ConstrSOSP.Supplement.NativeViolation
end

-- SuppNativeViolationSpec
section
namespace ConstrSOSP.Supplement.NativeViolation
open Matrix NativeGram
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}
private theorem subV_spec (v w : QVec d) : subV (List.ofFn v) (List.ofFn w) = List.ofFn (v-w) := by
  simp only [subV,List.length_ofFn,range_map]
  apply congrArg List.ofFn
  funext i
  simp [get,i.isLt]
private theorem subM_spec (h k : Rect d d ℚ) : subM (qrows h) (qrows k) = qrows (h-k) := by
  simp only [subM,qrows,List.length_ofFn,range_map]
  apply congrArg List.ofFn
  funext i
  simp only [List.getElem?_ofFn, dif_pos i.isLt,Option.getD_some,subV_spec]
  rfl
private theorem mv_spec (h : Rect d d ℚ) (v : QVec d) : mv (qrows h) (List.ofFn v) = List.ofFn (h.mulVec v) := by
  simp only [mv,qrows,←List.ofFn_comp',rowDot_vec]
  rfl
private theorem gramRows_spec (t : ℚ) (h : Rect d d ℚ) : gramRows t (qrows h) = qrows (gramTest t h) := by
  simp only [gramRows,qrows,List.length_ofFn,range_map]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have getq (s k : Fin d) : qentry (qrows h) s k = h s k := by simp [qentry,qrows,s.isLt,k.isLt]
  change (if i.val=j.val then t else 0) - (List.ofFn fun k : Fin d => qentry (qrows h) k i * qentry (qrows h) k j).sum = _
  rw [List.sum_ofFn]
  simp only [getq,gramTest,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases eq : i=j
  · subst j; simp
  · have hn : i.val ≠ j.val := fun e => eq (Fin.ext e)
    simp [eq,hn]

theorem check_correct (L L1 L2 : ℚ) (x : QVec d) (fx : ℚ) (gx : QVec d) (Hx : Rect d d ℚ)
    (y : QVec d) (fy : ℚ) (gy : QVec d) (Hy : Rect d d ℚ) (hl : 0≤L) (h1 : 0≤L1) (h2 : 0≤L2) :
    check L L1 L2 (List.ofFn x) fx (List.ofFn gx) (qrows Hx) (List.ofFn y) fy (List.ofFn gy) (qrows Hy) = true ↔
    Violation L L1 L2 (rv x) fx (rv gx) (ActiveKernel.toReal Hx) (rv y) fy (rv gy) (ActiveKernel.toReal Hy) := by
  rw [← arithmetic_correct _ _ _ _ _ _ _ _ _ _ _ hl h1 h2]
  have cs (z : Rect d d ℚ) : clearMatrix (qrows z) = pack (ActiveKernel.clear z) := clearMatrix_rows z
  simp only [check,residue1,residue2,subV_spec,subM_spec,mv_spec,rowDot_vec,gramRows_spec,cs,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,arithmetic,deltaNorm,error1,error2]
  have negP (z : Rect d d ℤ) : pos (pack z) ≠ true ↔ ¬z.PosSemidef := not_congr (pos_pack z)
  rw [negP]
  tauto
end ConstrSOSP.Supplement.NativeViolation
end

-- GenVerifier
section
namespace ConstrSOSP.Supplement.GenWire
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option backward.isDefEq.respectTransparency false
abbrev Point := List ℚ
abbrev StatTest := Instance × Point × Values → Bool
abbrev CheckInput := Instance × Bytes

def rowsOf (s : Instance) := s.2.1.1.2.2
def rhsOf (s : Instance) := s.2.1.2
def dimOf (s : Instance) := s.2.1.1.2.1
def params (s : Instance) := s.2.2.1
def oracleOf (s : Instance) := s.2.2.2
def proper (s : Instance) (x : Point) : Bool :=
  decide (x.length=dimOf s) && inside (rowsOf s) (rhsOf s) x

noncomputable def pairBad (s : Instance) (x : Point) (a : Values) (y : Point) (b : Values) :=
  NativeViolation.check (params s).1 (params s).2.1 (params s).2.2 x a.1 a.2.1 a.2.2 y b.1 b.2.1 b.2.2

noncomputable def validAnswer (K : ℕ) (check : StatTest) (s : Instance) (w : Bytes) : Bool :=
  let tag := w.head?.getD false
  let pair := candidates w
  let a := evalData K (oracleOf s) pair.1
  let b := evalData K (oracleOf s) pair.2
  decide (answerWrite tag pair.1 pair.2=w) && proper s pair.1 &&
    (if tag then proper s pair.2 && pairBad s pair.1 a pair.2 b
     else check (s,pair.1,a))

variable {X : Type} [Coding X] [Inhabited X]
theorem boolAndP {f g : X → Bool} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x && g x) :=
  Automatic.Poly.comp (f:=fun p : Bool × Bool => p.1 && p.2) Automatic.Poly.bool_and (Automatic.Poly.pair hf hg)
theorem properP {s : X → Instance} {x : X → Point} (hs : Automatic.Poly s) (hx : Automatic.Poly x) :
    Automatic.Poly (fun a => proper (s a) (x a)) := by
  unfold proper
  apply boolAndP (Automatic.Poly.nat_eq_comp (Automatic.Poly.comp Automatic.Poly.list_length hx) _)
  · unfold rowsOf rhsOf; exact insideP (by fun_prop) (by fun_prop) hx
  · unfold dimOf; fun_prop
theorem validAnswerP (K : ℕ) (check : StatTest) (hc : Automatic.Poly check) :
    Automatic.Poly (fun p : CheckInput => validAnswer K check p.1 p.2) := by
  let t : CheckInput → Bool := fun p => p.2.head?.getD false
  let x : CheckInput → Point := fun p => (candidates p.2).1
  let y : CheckInput → Point := fun p => (candidates p.2).2
  let a := fun p : CheckInput => evalData K (oracleOf p.1) (x p)
  let b := fun p : CheckInput => evalData K (oracleOf p.1) (y p)
  have ht : Automatic.Poly t := Automatic.Poly.comp (Automatic.Poly.list_head false) Automatic.Poly.snd
  have hp := Automatic.Poly.comp (f:=candidates) candidatesP (Automatic.Poly.snd (α:=Instance) (β:=Bytes))
  have hx : Automatic.Poly x := Automatic.Poly.comp Automatic.Poly.fst hp
  have hy : Automatic.Poly y := Automatic.Poly.comp Automatic.Poly.snd hp
  have ha : Automatic.Poly a := evalDataP K (by unfold oracleOf; fun_prop) hx
  have hb : Automatic.Poly b := evalDataP K (by unfold oracleOf; fun_prop) hy
  change Automatic.Poly (fun p : CheckInput => decide (answerWrite (t p) (x p) (y p)=p.2) && proper p.1 (x p) && (if t p then proper p.1 (y p) && pairBad p.1 (x p) (a p) (y p) (b p) else check (p.1,x p,a p)))
  apply boolAndP (boolAndP (eqBytesP (answerWriteP ht hx hy) Automatic.Poly.snd) (properP Automatic.Poly.fst hx))
  apply Automatic.Poly.ite_prop (by simpa using ht)
  · apply boolAndP (properP Automatic.Poly.fst hy)
    unfold pairBad params
    exact NativeViolation.checkP (by fun_prop) (by fun_prop) (by fun_prop) hx (Automatic.Poly.comp Automatic.Poly.fst ha)
      (by exact Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd ha))
      (by exact Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd ha)) hy
      (Automatic.Poly.comp Automatic.Poly.fst hb) (Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hb))
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hb))
  · exact Automatic.Poly.comp hc (Automatic.Poly.pair Automatic.Poly.fst (Automatic.Poly.pair hx ha))
end ConstrSOSP.Supplement.GenWire
end

-- SuppFixedQE
section
namespace ConstrSOSP.Supplement.FixedQE
open Polynomial
variable {A : Type}

inductive Generated (R : Subring (A → ℝ)) : Set A → Prop
  | pos (f : R) : Generated R {a | 0 < f.val a}
  | compl {s} : Generated R s → Generated R sᶜ
  | inter {s t} : Generated R s → Generated R t → Generated R (s ∩ t)

theorem empty (R : Subring (A → ℝ)) : Generated R ∅ := by
  simpa using Generated.pos (R:=R) 0

theorem union {R : Subring (A → ℝ)} {s t : Set A} (hs : Generated R s) (ht : Generated R t) :
    Generated R (s ∪ t) := by
  rw [show s ∪ t = (sᶜ ∩ tᶜ)ᶜ by ext x; simp; tauto]
  exact (hs.compl.inter ht.compl).compl

theorem biUnion {R : Subring (A → ℝ)} {I : Type} (s : Finset I) (f : I → Set A)
    (h : ∀ i ∈ s, Generated R (f i)) : Generated R (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty R
  | insert i s hi ih =>
    simpa using union (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

noncomputable def evaluate (R : Subring (A → ℝ)) : Polynomial R →+* ((A × ℝ) → ℝ) :=
  RingHom.pi fun t => (Polynomial.evalRingHom t.2).comp
    (Polynomial.mapRingHom ((Pi.evalRingHom (fun _ : A => ℝ) t.1).comp R.subtype))

noncomputable def extend (R : Subring (A → ℝ)) : Subring ((A × ℝ) → ℝ) := (evaluate R).range

theorem support {R : Subring (A → ℝ)} {s : Set (A × ℝ)} (hs : Generated (extend R) s) :
    ∃ F : Finset (Polynomial R), ∀ u v : A × ℝ,
      (∀ p ∈ F, SignType.sign (evaluate R p u) = SignType.sign (evaluate R p v)) → (u ∈ s ↔ v ∈ s) := by
  classical
  induction hs with
  | pos f =>
    obtain ⟨p,he⟩ := f.property
    refine ⟨{p},fun u v h => ?_⟩
    have e := h p (Finset.mem_singleton_self _)
    rw [he] at e
    change 0 < f.val u ↔ 0 < f.val v
    rw [← sign_eq_one_iff,← sign_eq_one_iff,e]
  | compl hs ih =>
    obtain ⟨F,h⟩ := ih
    exact ⟨F,fun u v eq => not_congr (h u v eq)⟩
  | inter hs ht ih it =>
    obtain ⟨F,h⟩ := ih
    obtain ⟨G,g⟩ := it
    exact ⟨F∪G,fun u v eq => and_congr (h u v (fun p hp => eq p (Finset.mem_union_left _ hp)))
      (g u v (fun p hp => eq p (Finset.mem_union_right _ hp)))⟩

theorem project {R : Subring (A → ℝ)} {s : Set (A × ℝ)} (hs : Generated (extend R) s) :
    Generated R {a | ∃ x : ℝ, (a,x) ∈ s} := by
  classical
  obtain ⟨F,supports⟩ := support hs
  let pat (t : A × ℝ) (i : F) := SignType.sign (evaluate R i.val t)
  let patterns := Finset.univ.filter (fun n : F → SignType => ∃ t ∈ s, pat t=n)
  let cell (n : F → SignType) := {a : A | ∃ x : ℝ, ∀ i, pat (a,x) i = n i}
  have hc (n : F → SignType) : Generated R (cell n) := by
    have qr := NonsmoothLojasiewicz.Continuous.tarski_seidenberg_parametric R (Finset.univ : Finset F)
      Subtype.val n {t | Generated R t} (fun f hf => Generated.pos ⟨f,hf⟩)
      (fun _ h => Generated.compl h) (fun _ h _ g => Generated.inter h g)
    change Generated R _ at qr
    simpa [cell,pat,evaluate] using qr
  have eq : {a | ∃ x : ℝ, (a,x) ∈ s} = ⋃ n ∈ patterns, cell n := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_iUnion,exists_prop]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨pat (a,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(a,x),hx,rfl⟩⟩,x,fun _ => rfl⟩
    · rintro ⟨n,hn,x,hx⟩
      obtain ⟨t,ht,he⟩ := (Finset.mem_filter.mp hn).2
      refine ⟨x,(supports t (a,x) ?_).mp ht⟩
      intro p hp
      exact (congrFun he ⟨p,hp⟩).trans (hx ⟨p,hp⟩).symm
  rw [eq]
  exact biUnion patterns cell (fun n _ => hc n)

end ConstrSOSP.Supplement.FixedQE
end

-- SuppQECompiler
section
namespace ConstrSOSP.Supplement.FixedQE
open Polynomial OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {A : Type}

noncomputable def rational [Coding A] : Subring (A → ℝ) where
  carrier := {g | ∃ f : A → ℚ, OAI.MetricKMedian.Binary.Automatic.Poly f ∧ ∀ a, g a = (f a:ℝ)}
  zero_mem' := ⟨fun _ => 0, Automatic.Poly.const 0,by simp⟩
  one_mem' := ⟨fun _ => 1, Automatic.Poly.const 1,by simp⟩
  neg_mem' := by
    rintro g ⟨f,h,e⟩
    exact ⟨fun x => -(f x),OAI.MetricKMedian.Binary.Automatic.Poly.comp (f:=fun q : ℚ => -q) (OAI.MetricKMedian.Binary.Automatic.Poly.of_program PolyProgram.ratNeg) h,
      fun x => by simp [e]⟩
  add_mem' := by
    rintro u v ⟨f,h,e⟩ ⟨g,i,j⟩
    exact ⟨fun x => f x+g x, OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.rat_add (OAI.MetricKMedian.Binary.Automatic.Poly.pair h i),fun x => by simp [e,j]⟩
  mul_mem' := by
    rintro u v ⟨f,h,e⟩ ⟨g,i,j⟩
    exact ⟨fun x => f x*g x, OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.rat_mul (OAI.MetricKMedian.Binary.Automatic.Poly.pair h i),fun x => by simp [e,j]⟩

theorem compile [Coding A] {s : Set A} (hs : Generated rational s) :
    ∃ check : A → Bool, OAI.MetricKMedian.Binary.Automatic.Poly check ∧ ∀ a, check a=true ↔ a∈s := by
  induction hs with
  | pos f =>
    obtain ⟨q,h,eq⟩ := f.property
    refine ⟨fun a => decide (0<q a),OAI.MetricKMedian.Binary.Automatic.Poly.rat_lt_comp (Automatic.Poly.const 0) h,?_⟩
    intro a
    change decide (0<q a)=true ↔ 0<f.val a
    simp [eq]
  | compl hs ih =>
    obtain ⟨p,h,e⟩ := ih
    exact ⟨fun a => !(p a),OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.bool_not h,fun a => by simpa using not_congr (e a)⟩
  | inter hs ht ih it =>
    obtain ⟨p,h,e⟩ := ih
    obtain ⟨q,g,j⟩ := it
    exact ⟨fun a => p a && q a,OAI.MetricKMedian.Binary.Automatic.Poly.comp OAI.MetricKMedian.Binary.Automatic.Poly.bool_and (OAI.MetricKMedian.Binary.Automatic.Poly.pair h g),fun a => by simp [e,j]⟩

@[reducible] def Env (A : Type) : ℕ → Type
  | 0 => A
  | n+1 => Env A n × ℝ
noncomputable def tower (R : Subring (A → ℝ)) : (n : ℕ) → Subring (Env A n → ℝ)
  | 0 => R
  | n+1 => extend (tower R n)

def supply (a : A) : (n : ℕ) → (Fin n → ℝ) → Env A n
  | 0,_ => a
  | n+1,t => (supply a n (Fin.init t),t (Fin.last n))

theorem eliminate (R : Subring (A → ℝ)) (n : ℕ) (s : Set (Env A n)) (h : Generated (tower R n) s) :
    Generated R {a | ∃ t : Fin n → ℝ, supply a n t ∈ s} := by
  induction n with
  | zero =>
    change Generated R {a : A | ∃ t : Fin 0 → ℝ, a ∈ s}
    change Generated R s at h
    rw [show {a : A | ∃ _t : Fin 0 → ℝ, a∈s} = s by ext a; exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨fun i => Fin.elim0 i,h⟩⟩]
    exact h
  | succ n ih =>
    have step : Generated (tower R n) {u | ∃ x : ℝ, (u,x) ∈ s} := project h
    have g := ih _ step
    convert! g using 1
    ext a
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨Fin.init t,t (Fin.last n),ht⟩
    · rintro ⟨t,x,hx⟩
      refine ⟨Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) t x,?_⟩
      change (supply a n (Fin.init (Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) t x)), Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) t x (Fin.last n)) ∈ s
      rwa [Fin.init_snoc,Fin.snoc_last]

theorem lift_mem (R : Subring (A → ℝ)) {f : A → ℝ} (h : f∈R) :
    (fun t : A × ℝ => f t.1) ∈ extend R := by
  exact ⟨C ⟨f,h⟩,by funext p; simp [evaluate]⟩
theorem last_mem (R : Subring (A → ℝ)) :
    (fun t : A × ℝ => t.2) ∈ extend R := by
  exact ⟨X,by funext p; simp [evaluate]⟩

end ConstrSOSP.Supplement.FixedQE
end

-- QETower
section
namespace ConstrSOSP.Supplement.FixedQE
variable {A : Type}

def base (n : ℕ) : Env A n → A :=
  match n with
  | 0 => id
  | n+1 => fun t => base n t.1
theorem base_supply (a : A) (n : ℕ) (t : Fin n → ℝ) : base n (supply a n t)=a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

def varAt (n : ℕ) (i : Fin n) : Env A n → ℝ :=
  match n with
  | 0 => Fin.elim0 i
  | n+1 => Fin.lastCases (fun t : Env A (n+1) => t.2) (fun j t => varAt n j t.1) i
theorem var_supply (a : A) (n : ℕ) (t : Fin n → ℝ) (i : Fin n) :
    varAt n i (supply a n t) = t i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [varAt,supply]
    · simpa [varAt,supply,Fin.init] using ih (Fin.init t) j

theorem base_mem (R : Subring (A → ℝ)) (n : ℕ) (f : R) :
    (fun t : Env A n => f.val (base n t)) ∈ tower R n := by
  induction n with
  | zero => exact f.property
  | succ n ih => exact lift_mem _ ih

theorem var_mem (R : Subring (A → ℝ)) (n : ℕ) (i : Fin n) :
    (varAt (A:=A) n i) ∈ tower R n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [varAt,tower] using last_mem (tower R n)
    · simpa [varAt,tower] using lift_mem (tower R n) (ih j)

theorem compare_lt (R : Subring (A → ℝ)) (f g : R) :
    Generated R {a | f.val a < g.val a} := by simpa [sub_pos] using Generated.pos (R:=R) (g-f)
theorem compare_le (R : Subring (A → ℝ)) (f g : R) :
    Generated R {a | f.val a ≤ g.val a} := by
  have eq : {a | f.val a ≤ g.val a}=({a | g.val a<f.val a})ᶜ := by ext; simp
  exact eq ▸ (compare_lt R g f).compl
theorem compare_eq (R : Subring (A → ℝ)) (f g : R) :
    Generated R {a | f.val a = g.val a} := by
  have eq : {a | f.val a = g.val a}={a | f.val a≤g.val a} ∩ {a | g.val a≤f.val a} :=
    Set.ext fun _ => le_antisymm_iff
  exact eq ▸ (compare_le R f g).inter (compare_le R g f)

theorem and' {R : Subring (A → ℝ)} {P Q : A → Prop} (hp : Generated R {a | P a})
    (hq : Generated R {a | Q a}) : Generated R {a | P a ∧ Q a} := hp.inter hq
theorem or' {R : Subring (A → ℝ)} {P Q : A → Prop} (hp : Generated R {a | P a})
    (hq : Generated R {a | Q a}) : Generated R {a | P a ∨ Q a} := union hp hq

theorem finite_all {R : Subring (A → ℝ)} {I : Type} [Fintype I] (P : I → A → Prop)
    (h : ∀ i, Generated R {a | P i a}) : Generated R {a | ∀ i, P i a} := by
  classical
  have hh := biUnion (R:=R) (Finset.univ : Finset I) (fun i => ({a | P i a}:Set A)ᶜ) (fun i _ => (h i).compl)
  have eq : {a | ∀ i, P i a} = (⋃ i ∈ (Finset.univ : Finset I), ({a | P i a} : Set A)ᶜ)ᶜ := by ext; simp
  exact eq ▸ hh.compl

end ConstrSOSP.Supplement.FixedQE
end

-- SimplexChecker
section
namespace ConstrSOSP.Supplement.FixedQE
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {A : Type} [Coding A]

def BadSimplex (k d : ℕ) (v : Fin k → Fin d → ℚ) (x g : Fin d → ℚ)
    (H : Fin d → Fin d → ℚ) (eg eh : ℚ) : Prop :=
  ∃ t : Fin k → ℝ,
    let u := fun i => (∑ j, t j * (v j i:ℝ)) - (x i:ℝ)
    let slope := ∑ i, (g i:ℝ)*u i
    let bend := ∑ i, u i * ∑ j, (H i j:ℝ)*u j
    (∀ j, 0 ≤ t j) ∧ (∑ j, t j)=1 ∧ (∑ i, (u i)^2)≤1 ∧
      (slope < -(eg:ℝ) ∨ (slope ≤ 0 ∧ bend < -(eh:ℝ)))

theorem simplex_compiler (k d : ℕ) (v : Fin k → Fin d → A → ℚ) (x g : Fin d → A → ℚ)
    (H : Fin d → Fin d → A → ℚ) (eg eh : A → ℚ) (hv : ∀ i j, OAI.MetricKMedian.Binary.Automatic.Poly (v i j))
    (hx : ∀ i, OAI.MetricKMedian.Binary.Automatic.Poly (x i)) (hg : ∀ i, OAI.MetricKMedian.Binary.Automatic.Poly (g i)) (hH : ∀ i j, OAI.MetricKMedian.Binary.Automatic.Poly (H i j))
    (hE : OAI.MetricKMedian.Binary.Automatic.Poly eg) (hF : OAI.MetricKMedian.Binary.Automatic.Poly eh) :
    ∃ check : A → Bool, OAI.MetricKMedian.Binary.Automatic.Poly check ∧ ∀ a,
      check a=true ↔ BadSimplex k d (fun i j => v i j a) (fun i => x i a)
        (fun i => g i a) (fun i j => H i j a) (eg a) (eh a) := by
  let R := rational (A:=A)
  let S := tower R k
  let par (f : A → ℚ) (p : OAI.MetricKMedian.Binary.Automatic.Poly f) : S :=
    ⟨fun z => (f (base k z):ℝ),base_mem R k ⟨fun a => (f a:ℝ),f,p,fun _ => rfl⟩⟩
  let w (j : Fin k) : S := ⟨varAt k j, var_mem R k j⟩
  let u (i : Fin d) : S := (∑ j, w j * par (v j i) (hv j i))-par (x i) (hx i)
  let D : S := ∑ i, (u i)^2
  let L : S := ∑ i, par (g i) (hg i)*u i
  let Q : S := ∑ i, u i * ∑ j, par (H i j) (hH i j)*u j
  let f (z : Env A k) := (∀ j, 0 ≤ (w j).val z) ∧ ((∑ j, w j : S).val z = 1) ∧
    D.val z ≤ 1 ∧ (L.val z < -(par eg hE).val z ∨ (L.val z ≤ 0 ∧ Q.val z < -(par eh hF).val z))
  have formula : Generated S {z | f z} := by
    exact and' (finite_all _ (fun j => compare_le S 0 (w j))) (and' (compare_eq S (∑ j, w j) 1)
      (and' (compare_le S D 1) (or' (compare_lt S L (-par eg hE))
        (and' (compare_le S L 0) (compare_lt S Q (-par eh hF))))))
  obtain ⟨check,time,correct⟩ := compile (eliminate R k _ formula)
  refine ⟨check,time,fun a => (correct a).trans ?_⟩
  change (∃ t : Fin k → ℝ, f (supply a k t)) ↔ _
  unfold BadSimplex
  apply exists_congr
  intro t
  simp [f,D,L,Q,u,w,par,base_supply,var_supply,Pi.pow_apply,Finset.sum_apply]

end ConstrSOSP.Supplement.FixedQE
end

-- SimplexNumeric
section
namespace ConstrSOSP.Supplement.FixedQE
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
abbrev VData := List ℚ
abbrev MData := List VData
abbrev Numeric := MData × VData × VData × MData × ℚ × ℚ

def atV (a : VData) (i : ℕ) := a[i]?.getD 0
def atM (a : MData) (i j : ℕ) := atV (a[i]?.getD []) j

theorem vector_at {A : Type} [Coding A] {v : A → VData} (h : OAI.MetricKMedian.Binary.Automatic.Poly v) (i : ℕ) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => atV (v a) i) := OAI.MetricKMedian.Binary.Automatic.Poly.list_getD_comp 0 h (Automatic.Poly.const i)
theorem matrix_at {A : Type} [Coding A] {v : A → MData} (h : OAI.MetricKMedian.Binary.Automatic.Poly v) (i j : ℕ) :
    OAI.MetricKMedian.Binary.Automatic.Poly (fun a => atM (v a) i j) := vector_at (OAI.MetricKMedian.Binary.Automatic.Poly.list_getD_comp [] h (Automatic.Poly.const i)) j

theorem numeric_exists (k d : ℕ) : ∃ f : Numeric → Bool, OAI.MetricKMedian.Binary.Automatic.Poly f ∧ ∀ p,
    f p=true ↔ BadSimplex k d (fun i j => atM p.1 i j) (fun i => atV p.2.1 i)
      (fun i => atV p.2.2.1 i) (fun i j => atM p.2.2.2.1 i j) p.2.2.2.2.1 p.2.2.2.2.2 := by
  apply simplex_compiler
  · intro i j; exact matrix_at OAI.MetricKMedian.Binary.Automatic.Poly.fst i j
  · intro i; exact vector_at (by fun_prop) i
  · intro i; exact vector_at (by fun_prop) i
  · intro i j; exact matrix_at (by fun_prop) i j
  · fun_prop
  · fun_prop

noncomputable def simplexTest (k d : ℕ) : Numeric → Bool := (numeric_exists k d).choose
theorem simplexTestP (k d : ℕ) : OAI.MetricKMedian.Binary.Automatic.Poly (simplexTest k d) := (numeric_exists k d).choose_spec.1
theorem simplexTest_spec {k d : ℕ} (v : Fin k → Fin d → ℚ) (x g : Fin d → ℚ) (H : Fin d → Fin d → ℚ) (eg eh : ℚ) :
    simplexTest k d (List.ofFn (fun i => List.ofFn (v i)),List.ofFn x,List.ofFn g,List.ofFn (fun i => List.ofFn (H i)),eg,eh)=true ↔
      BadSimplex k d v x g H eg eh := by
  have eq := (numeric_exists k d).choose_spec.2 (List.ofFn (fun i => List.ofFn (v i)),List.ofFn x,List.ofFn g,List.ofFn (fun i => List.ofFn (H i)),eg,eh)
  simpa [simplexTest,atM,atV] using eq
end ConstrSOSP.Supplement.FixedQE
end

-- SimplexOfficial
section
namespace ConstrSOSP.Supplement.FixedQE
open FixedStep FixedStep.Quadratic Matrix
variable {d m k : ℕ}

def displacement (v : Fin k → Vec d) (x : Vec d) (t : Fin k → ℝ) : Fin d → ℝ :=
  (∑ j, t j • coords (v j)) - coords x
theorem bad_iff (v : Fin k → Vec d) (x g : Vec d) (H : Matrix (Fin d) (Fin d) ℚ) (eg eh : ℚ) :
    BadSimplex k d v x g H eg eh ↔ ∃ t, (∀ j,0≤t j) ∧ (∑ j,t j)=1 ∧
    let u := displacement v x t
    ApproxVI.euclNorm u ≤ 1 ∧
      (coords g ⬝ᵥ u < -(eg:ℝ) ∨ (coords g ⬝ᵥ u ≤ 0 ∧ u ⬝ᵥ (liftMat H).mulVec u < -(eh:ℝ))) := by
  unfold BadSimplex
  apply exists_congr
  intro t
  dsimp only
  have hu (i : Fin d) : displacement v x t i = (∑ j, t j*(v j i:ℝ))-(x i:ℝ) := by
    simp [displacement,coords,Finset.sum_apply]
  simp only [ApproxVI.euclNorm,Real.sqrt_le_one,dotProduct,Matrix.mulVec,hu,coords,liftMat,Matrix.of_apply]

theorem weighted_feasible (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (v : Fin k → Vec d)
    (hv : ∀ j, v j ∈ vertices A b) (t : Fin k → ℝ) (ht : ∀ j,0≤t j) (sum : (∑ j,t j)=1) :
    (∑ j, t j • coords (v j)) ∈ Poly (fun j => coords (A j)) (coords b) := by
  intro i
  rw [dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul]
  calc
    ∑ j, t j * (coords (A i) ⬝ᵥ coords (v j)) ≤ ∑ j, t j*(b i:ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (list_feasible A b (hv j) i) (ht j)
    _ = _ := by rw [←Finset.sum_mul,sum,one_mul]

theorem official_simplexes (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (x g : Vec d)
    (H : Matrix (Fin d) (Fin d) ℚ) (eg eh : ℚ)
    (bound : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    IsSOSP2 (fun i => coords (A i)) (coords b) eg eh (coords x) (coords g) (liftMat H) ↔
      coords x ∈ Poly (fun i => coords (A i)) (coords b) ∧
      ∀ k ≤ d+1, ∀ v : Fin k → Vec d, (∀ i, v i ∈ vertices A b) → ¬ BadSimplex k d v x g H eg eh := by
  classical
  constructor
  · rintro ⟨hx,station⟩
    refine ⟨hx,fun k _ v hv hbad => ?_⟩
    obtain ⟨t,ht,sum,ball,bad⟩ := (bad_iff v x g H eg eh).mp hbad
    let u := displacement v x t
    have feasible : coords x + u ∈ Poly (fun i => coords (A i)) (coords b) := by
      simpa [u,displacement] using weighted_feasible A b v hv t ht sum
    obtain ⟨first,second⟩ := station u feasible ball
    exact bad.elim (not_lt_of_ge first) (fun ⟨h,q⟩ => (not_lt_of_ge (second h)) q)
  · rintro ⟨hx,good⟩
    refine ⟨hx,?_⟩
    intro u mem ball
    obtain ⟨k,v,t,hk,verts,positive,sum,eq⟩ := simplex A b (coords x+u) bound mem
    have he : displacement v x t=u := by rw [displacement,eq]; abel
    have cert := good k hk v verts
    by_contra! bad
    apply cert
    apply (bad_iff v x g H eg eh).mpr
    refine ⟨t,fun j => (positive j).le,sum,?_⟩
    dsimp only
    rw [he]
    refine ⟨ball,?_⟩
    exact (lt_or_ge (coords g ⬝ᵥ u) (-(eg:ℝ))).imp_right bad

end ConstrSOSP.Supplement.FixedQE
end

-- FixedStation
section
namespace ConstrSOSP.Supplement.FixedQE
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FixedStep FixedStep.NativeVertex Matrix
abbrev FixedInput := (MData × VData) × VData × VData × MData × ℚ × ℚ

noncomputable def station (d : ℕ) (p : FixedInput) : Bool :=
  accepted d p.1.1 p.1.2 p.2.1 &&
  !someList d (enumerate d p.1.1 p.1.2) (fun k vs => simplexTest k d (vs,p.2))

theorem stationP (d : ℕ) : Automatic.Poly (station d) := by
  let v : FixedInput → MData := fun p => enumerate d p.1.1 p.1.2
  let test := fun (k : Fin (d+2)) (p : FixedInput) (l : MData) => simplexTest k d (l,p.2)
  have hv : Automatic.Poly v := Automatic.Poly.comp (f:=fun a : MData × VData => enumerate d a.1 a.2) (enumerateP d) Automatic.Poly.fst
  have ht (k : Fin (d+2)) : Automatic.Poly (fun q : FixedInput × MData => test k q.1 q.2) :=
    Automatic.Poly.comp (f:=simplexTest k d) (g:=fun q : FixedInput × MData => (q.2,q.1.2)) (simplexTestP k d)
      (Automatic.Poly.pair Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
  have hp := someListP (test:=test) d hv ht
  have ha : Automatic.Poly (fun p : FixedInput => accepted d p.1.1 p.1.2 p.2.1) := acceptedP d (by fun_prop) (by fun_prop) (by fun_prop)
  exact Automatic.Poly.comp (f:=fun q : Bool × Bool => q.1 && q.2)
    (g:=fun p : FixedInput => (accepted d p.1.1 p.1.2 p.2.1, !(someList d (v p) (fun k => test k p))))
    Automatic.Poly.bool_and (Automatic.Poly.pair ha (Automatic.Poly.comp (f:=Bool.not) Automatic.Poly.bool_not hp))

theorem station_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (x g : Vec d)
    (H : Matrix (Fin d) (Fin d) ℚ) (eg eh : ℚ)
    (bound : Bornology.IsBounded (Poly (fun i => coords (A i)) (coords b))) :
    station d ((pack A,List.ofFn b),List.ofFn x,List.ofFn g,pack H,eg,eh)=true ↔
    IsSOSP2 (fun i => coords (A i)) (coords b) eg eh (coords x) (coords g) (Quadratic.liftMat H) := by
  rw [official_simplexes _ _ _ _ _ _ _ bound]
  have flip (q : Bool) : (!q)=true ↔ ¬q=true := by cases q <;> decide
  simp only [station,Bool.and_eq_true,flip,someList_iff,accepted_iff]
  have feas : A *ᵥ x ≤ b ↔ coords x ∈ Poly (fun i => coords (A i)) (coords b) := by
    constructor <;> intro h i
    · have hi := h i
      change (∑ j, A i j * x j) ≤ b i at hi
      change (∑ j, (A i j:ℝ)*(x j:ℝ)) ≤ (b i:ℝ)
      exact_mod_cast hi
    · have hi := h i
      change (∑ j, (A i j:ℝ)*(x j:ℝ)) ≤ (b i:ℝ) at hi
      change (∑ j, A i j * x j) ≤ b i
      exact_mod_cast hi
  rw [feas]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk vs hv hb
    let l := List.ofFn (fun i => List.ofFn (vs i))
    apply h
    refine ⟨⟨k,by omega⟩,l,by simp [l],?_,(simplexTest_spec vs x g H eg eh).mpr hb⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (listed_iff A b _).mpr ⟨_,hv i,rfl⟩
  · rintro good ⟨k,l,hl,sub,hbad⟩
    let row (i : Fin k.val) := l.get (i.cast hl.symm)
    have all (i : Fin k.val) := (listed_iff A b _).mp (sub (row i) (List.get_mem _ _))
    choose v hv he using all
    have rows : List.ofFn (fun i => List.ofFn (v i)) = l := by
      simp_rw [he]
      apply List.ext_getElem <;> simp [row,hl]
    apply good k (by omega) v hv
    apply (simplexTest_spec v x g H eg eh).mp
    simpa [rows,pack] using hbad
end ConstrSOSP.Supplement.FixedQE
end

-- FixedVerifierRelease
section
-- GenVerifierSpec source
namespace ConstrSOSP.Supplement.GenWire
open Matrix QAlgorithms.LocalHamiltonian CardinalMatching FixedStep
variable {m d : ℕ} {K T : ℕ}
theorem check_relation (check : StatTest) (P : Predicate) (t : Bytes)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (e h L L1 L2 : ℚ) (f g H : Bytes)
    (hL : 0≤L) (h1 : 0≤L1) (h2 : 0≤L2)
    (ev : ∀ x : Vec d, coords x ∈ Poly (fun i => coords (A i)) (coords b) →
      ∃ v grad hess, EvalsD d K T f g H x v grad hess)
    (spec : ∀ (x grad : Vec d) (hess : Matrix (Fin d) (Fin d) ℚ) (v : ℚ),
      check (rawData e h A b L L1 L2 T f g H,List.ofFn x,(v,List.ofFn grad,matrixRows hess))=true ↔
      pointOK P A b e h L1 x grad hess)
    (domain : ∀ x grad hess, pointOK P A b e h L1 x grad hess →
      coords x ∈ Poly (fun i => coords (A i)) (coords b)) :
    validAnswer K check (rawData e h A b L L1 L2 T f g H) t = true ↔
    Relation P K t m d A b e h L L1 L2 T f g H := by
  have bothTrue {a b : Bool} (ha : a=true) (hb : b=true) : (a && b)=true := by simp [ha,hb]
  let I := rawData e h A b L L1 L2 T f g H
  let x := (candidates t).1
  let y := (candidates t).2
  let tag := t.head?.getD false
  let vals := evalData K (oracleOf I)
  have propT (u : Vec d) : proper I (List.ofFn u)=true ↔ coords u ∈ Poly (fun i => coords (A i)) (coords b) := by
    simpa [I,proper,dimOf,rowsOf,rhsOf,rawData] using inside_iff A b u
  have propL (u : Point) (hu : proper I u=true) : u.length=d := by
    have both : decide (u.length=dimOf I)=true ∧ inside (rowsOf I) (rhsOf I) u=true := by simpa only [proper,Bool.and_eq_true] using hu
    exact of_decide_eq_true both.1
  have valsOK (u grad : Vec d) (hes : Matrix (Fin d) (Fin d) ℚ) (v : ℚ) (hh : EvalsD d K T f g H u v grad hes) :
      vals (List.ofFn u) = (v,List.ofFn grad,matrixRows hes) := evalData_iff_witness hh
  change (decide (answerWrite tag x y=t) && proper I x && (if tag then proper I y && pairBad I x (vals x) y (vals y) else check (I,x,vals x)))=true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨eq,good⟩,pass⟩
    obtain ⟨u,hu⟩ := as_vector x (propL x good)
    rw [←hu] at eq good pass
    have fu := (propT u).mp good
    obtain ⟨v,grad,hes,hh⟩ := ev u fu
    rw [valsOK _ _ _ _ hh] at pass
    cases ht : tag with
    | false =>
      simp only [ht,Bool.false_eq_true,if_false] at pass
      exact Or.inl ⟨u,v,grad,hes,by simpa [answerWrite,ht,vectorWrite_ofFn] using eq.symm,hh,(spec _ _ _ _).mp pass⟩
    | true =>
      simp only [ht,if_true,Bool.and_eq_true] at pass
      obtain ⟨w,hw⟩ := as_vector y (propL y pass.1)
      rw [←hw] at eq pass
      have fw := (propT w).mp pass.1
      obtain ⟨v',grad',hes',hh'⟩ := ev w fw
      have bad := pass.2
      rw [valsOK _ _ _ _ hh'] at bad
      refine Or.inr ⟨u,w,v,v',grad,grad',hes,hes',?_,fu,fw,hh,hh',?_⟩
      · simpa [answerWrite,ht,vectorWrite_ofFn] using eq.symm
      · exact (NativeViolation.check_correct _ _ _ _ _ _ _ _ _ _ _ hL h1 h2).mp bad
  · rintro (⟨u,v,grad,hes,eq,hh,stat⟩|⟨u,w,v,v',grad,grad',hes,hes',eq,fu,fw,hh,hh',viol⟩)
    · have hn : tag=false := by simp [tag,eq]
      have evx : x=List.ofFn u := by simp only [x,eq,candidates_one]
      rw [hn,evx,valsOK _ _ _ _ hh]
      exact ⟨⟨by simp [answerWrite,vectorWrite_ofFn,eq],(propT _).mpr (domain _ _ _ stat)⟩,(spec _ _ _ _).mpr stat⟩
    · have hn : tag=true := by simp [tag,eq]
      have evx : x=List.ofFn u := by simp only [x,eq,candidates_two]
      have evy : y=List.ofFn w := by simp only [y,eq,candidates_two]
      rw [hn,evx,evy,valsOK _ _ _ _ hh,valsOK _ _ _ _ hh']
      exact ⟨⟨by simp [answerWrite,vectorWrite_ofFn,eq],(propT _).mpr fu⟩,bothTrue ((propT _).mpr fw)
        ((NativeViolation.check_correct _ _ _ _ _ _ _ _ _ _ _ hL h1 h2).mpr viol)⟩
end ConstrSOSP.Supplement.GenWire



-- GenChecker source
namespace ConstrSOSP.Supplement.GenWire
open FixedStep
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

noncomputable def chkRaw (K : ℕ) (check : StatTest) (p : Bytes × Bytes) := validAnswer K check (instanceRead p.1).1 p.2
theorem chkRawP (K : ℕ) (check : StatTest) (hc : Automatic.Poly check) : Automatic.Poly (chkRaw K check) :=
  Automatic.Poly.comp (f:=fun u : CheckInput => validAnswer K check u.1 u.2)
    (g:=fun p : Bytes × Bytes => ((instanceRead p.1).1,p.2)) (validAnswerP K check hc)
    (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp instanceP Automatic.Poly.fst)) Automatic.Poly.snd)

theorem raw_correct (P : Predicate) (D : ℕ → Prop) (K : ℕ) (check : StatTest)
    (stat : ∀ {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (e h L L1 L2 : ℚ) (T : ℕ) (f g H : Bytes),
      D d → 0<e → 0<h → 0<L1 → (ConstrSOSP.Poly (fun i => coords (A i)) (coords b)).Nonempty →
      Bornology.IsBounded (ConstrSOSP.Poly (fun i => coords (A i)) (coords b)) →
      ∀ (x grad : Vec d) (hes : Matrix (Fin d) (Fin d) ℚ) (v : ℚ),
      check (rawData e h A b L L1 L2 T f g H,List.ofFn x,(v,List.ofFn grad,matrixRows hes))=true ↔
      pointOK P A b e h L1 x grad hes)
    (domain : ∀ {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (e h l : ℚ) (x grad : Vec d) (hes : Matrix (Fin d) (Fin d) ℚ),
      pointOK P A b e h l x grad hes → coords x ∈ ConstrSOSP.Poly (fun i => coords (A i)) (coords b)) :
    ∀ s, (GenProblem K D P).valid s → ∀ t, chkRaw K check (s,t)=true ↔ (GenProblem K D P).answer s t := by
  rintro _ ⟨e,h,m,d,A,b,L,L1,L2,T,f,g,H,rfl,he,hh,hL,h1,h2,hd,ne,bd,ev⟩ t
  have read := instance_spec e h A b L L1 L2 T f g H []
  simp only [List.append_nil] at read
  simp only [chkRaw,read]
  rw [answer_relation]
  exact check_relation check P t A b e h L L1 L2 f g H hL.le h1.le h2.le ev
    (stat A b e h L L1 L2 T f g H hd he hh h1 ne bd) (domain A b e h L1)

theorem checker (P : Predicate) (D : ℕ → Prop) (K : ℕ) (check : StatTest) (hc : Automatic.Poly check)
    (stat : ∀ {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (e h L L1 L2 : ℚ) (T : ℕ) (f g H : Bytes),
      D d → 0<e → 0<h → 0<L1 → (ConstrSOSP.Poly (fun i => coords (A i)) (coords b)).Nonempty →
      Bornology.IsBounded (ConstrSOSP.Poly (fun i => coords (A i)) (coords b)) →
      ∀ (x grad : Vec d) (hes : Matrix (Fin d) (Fin d) ℚ) (v : ℚ),
      check (rawData e h A b L L1 L2 T f g H,List.ofFn x,(v,List.ofFn grad,matrixRows hes))=true ↔
      pointOK P A b e h L1 x grad hes)
    (domain : ∀ {m d : ℕ} (A : Fin m → Vec d) (b : Vec m) (e h l : ℚ) (x grad : Vec d) (hes : Matrix (Fin d) (Fin d) ℚ),
      pointOK P A b e h l x grad hes → coords x ∈ ConstrSOSP.Poly (fun i => coords (A i)) (coords b)) :
    ∃ V : List (Option (Bool ⊕ Bool)) → Bytes, CookPvsNP.PolyTimeComputable V ∧
      ∀ s, (GenProblem K D P).valid s → ∀ t,
        (V (LocalDescent.tag s t)=[true] ↔ (GenProblem K D P).answer s t) := by
  obtain ⟨V,hV,outputs⟩ := TaggedVerifier.realizes_pair (chkRaw K check) (chkRawP K check hc)
  refine ⟨V,hV,?_⟩
  rintro _ ⟨e,h,m,d,A,b,L,L1,L2,T,f,g,H,rfl,he,hh,hL,h1,h2,hd,ne,bd,ev⟩ t
  rw [outputs]
  change [chkRaw K check (_ ,t)] = [true] ↔ _
  simp only [List.cons.injEq,and_true]
  have read := instance_spec e h A b L L1 L2 T f g H []
  simp only [List.append_nil] at read
  simp only [chkRaw,read]
  rw [answer_relation]
  exact check_relation check P t A b e h L L1 L2 f g H hL.le h1.le h2.le ev
    (stat A b e h L L1 L2 T f g H hd he hh h1 ne bd) (domain A b e h L1)
end ConstrSOSP.Supplement.GenWire


-- FixedVerifier source
namespace ConstrSOSP.Supplement.GenWire
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FixedStep
noncomputable def fixedStat (d : ℕ) (p : Instance × Point × Values) : Bool :=
  FixedQE.station d ((rowsOf p.1,rhsOf p.1),p.2.1,p.2.2.2.1,p.2.2.2.2,p.1.1.1,p.1.1.2)
theorem fixedStatP (d : ℕ) : Automatic.Poly (fixedStat d) := by
  unfold fixedStat rowsOf rhsOf
  exact Automatic.Poly.comp (FixedQE.stationP d) (by fun_prop)
theorem fixed_raw_correct (d K : ℕ) :
    ∀ s, (FixedDimSosp2 d K).valid s → ∀ t, chkRaw K (fixedStat d) (s,t)=true ↔ (FixedDimSosp2 d K).answer s t := by
  apply raw_correct (check:=fixedStat d)
  · rintro m d' A b e h L L1 L2 T f g H rfl _ _ _ _ bd x grad hes v
    exact FixedQE.station_iff A b x grad hes e h bd
  · exact fun _ _ _ _ _ _ _ _ hx => hx.1

theorem fixed_verifiable (d K : ℕ) :
    ∃ V : List (Option (Bool ⊕ Bool)) → Bytes, CookPvsNP.PolyTimeComputable V ∧
      ∀ s, (FixedDimSosp2 d K).valid s → ∀ t,
        (V (LocalDescent.tag s t)=[true] ↔ (FixedDimSosp2 d K).answer s t) := by
  apply checker (check:=fixedStat d) (hc:=fixedStatP d)
  · rintro m d' A b e h L L1 L2 T f g H rfl _ _ _ _ bd x grad hes v
    exact FixedQE.station_iff A b x grad hes e h bd
  · exact fun _ _ _ _ _ _ _ _ hx => hx.1
end ConstrSOSP.Supplement.GenWire
end

-- SuppFixedMembership
section
namespace ConstrSOSP.Supplement

theorem fixed_dimension_membership (d K : ℕ) : InPLS (FixedDimSosp2 d K) :=
  FixedStep.FixedLoop.membership d K (GenWire.chkRaw K (GenWire.fixedStat d))
    (GenWire.chkRawP K _ (GenWire.fixedStatP d)) (GenWire.fixed_raw_correct d K)

end ConstrSOSP.Supplement
end

open ConstrSOSP.Supplement in
theorem solution : ∀ d0 : ℕ, 1 ≤ d0 → ∀ K : ℕ, InPLS (FixedDimSosp2 d0 K) := by
  intro d0 _ K
  exact fixed_dimension_membership d0 K

#print axioms solution
