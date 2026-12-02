-- Prove2me | solution 1 for ConstrSOSP.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-02T17:23:42.008138+00:00
-- url     : https://prove2.me/submissions/3eec47c4-2b26-495a-9d91-1db27221227e

import Mathlib
import Definitions.hex_d7.hex_86.Def_ConstrSOSP_Sosp1Box
import Definitions.hex_df.hex_14.Def_ConstrSOSP_Sosp2Box
import Theorems.hex_b3.hex_dc.Thm_ConstrSOSP_iter_pls_complete
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_cd.hex_44.Thm_ConstrSOSP_corollary_5_6
import Theorems.hex_b9.hex_5a.Thm_ConstrSOSP_lemma_B_3
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_26.hex_72.Def_OAILP_QF_BitStackProcedures
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_ca.hex_86.Thm_CookPvsNP_stack_program_correct
import Definitions.hex_19.hex_5a.Def_OAILP_QF_BitStackUnary
import Theorems.hex_97.hex_e6.Thm_CookPvsNP_tm_compose_poly_witness
import Definitions.hex_4c.hex_90.Def_ConstrSOSP_IsApproxKKT
import Definitions.hex_06.hex_b8.Def_ConstrSOSP_boxA
import Definitions.hex_d5.hex_07.Def_ConstrSOSP_boxB
import Definitions.hex_31.hex_bd.Def_ConstrSOSP_XRho
import Definitions.hex_c6.hex_48.Def_ConstrSOSP_IsSOSP1
import Definitions.hex_1d.hex_47.Def_ConstrSOSP_IsSOSP
import Definitions.hex_c9.hex_5b.Def_ConstrSOSP_IsSOSP2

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

namespace ConstrSOSP.Supplement.LocalDescent
abbrev Word := List Bool
abbrev PairWord := List (Option (Bool ⊕ Bool))
def tag (s t : Word) : PairWord := s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)


end ConstrSOSP.Supplement.LocalDescent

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

namespace ConstrSOSP.Thm51Wire
open QAlgorithms.LocalHamiltonian Supplement.NativeCodec
abbrev Word := List Bool
theorem bin_cancel {n m : ℕ} {s t : Word} (h : encBin n ++ s = encBin m ++ t) : n=m ∧ s=t := by
  have z := congrArg natRead h
  simpa only [natRead_enc,ratRead_enc,Prod.mk.injEq] using z

theorem rat_cancel {n m : ℚ} {s t : Word} (h : encRat n ++ s = encRat m ++ t) : n=m ∧ s=t := by
  have z := congrArg ratRead h
  simpa only [natRead_enc,ratRead_enc,Prod.mk.injEq] using z

private theorem unary_cancel {n m : ℕ} {s t : Word}
    (h : List.replicate n true ++ false :: s = List.replicate m true ++ false :: t) : n=m ∧ s=t := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp_all [List.replicate_succ]
    | succ m =>
      have k := ih (m:=m) (by simpa [List.replicate_succ] using h)
      exact ⟨congrArg Nat.succ k.1,k.2⟩

theorem block_cancel {a b s t : Word}
    (h : encBin a.length ++ (a ++ s) = encBin b.length ++ (b ++ t)) : a=b ∧ s=t := by
  obtain ⟨e,h⟩ := bin_cancel h
  have z := congrArg (List.take a.length) h
  have eq : a=b := by simpa [List.take_append_of_le_length, e] using z
  subst b
  exact ⟨rfl, List.append_cancel_left h⟩

theorem inst_inj {a b u v : ℚ} {n m : ℕ} {f g h j k l : Word}
    (e : encInst a b n f g h = encInst u v m j k l) : a=u ∧ b=v ∧ n=m ∧ f=j ∧ g=k ∧ h=l := by
  simp only [encInst,List.append_assoc,List.cons_append,List.nil_append] at e
  obtain ⟨e0,s1⟩ := rat_cancel (n:=a) (m:=u) e
  obtain ⟨e1,s2⟩ := rat_cancel (n:=b) (m:=v) s1
  obtain ⟨e2,s3⟩ := unary_cancel (n:=n) (m:=m) s2
  obtain ⟨e3,s4⟩ := block_cancel (a:=f) (b:=j) s3
  obtain ⟨e4,s5⟩ := block_cancel (a:=g) (b:=k) s4
  obtain ⟨_,e5⟩ := bin_cancel (n:=h.length) (m:=l.length) s5
  exact ⟨e0,e1,e2,e3,e4,e5⟩


end ConstrSOSP.Thm51Wire

section
namespace ConstrSOSP.Thm51Wire
open QAlgorithms.LocalHamiltonian Supplement.NativeCodec OAI.MetricKMedian.Binary
open Supplement

def precision (h : ℚ) := h*h/(200*((1+h)*(1+h)))
def reword (s : Word) : Word :=
  let pair := ratRead (ratRead s).2
  let q := precision pair.1
  encRat (q*q) ++ (encRat q ++ pair.2)

theorem reword_eq (e h : ℚ) (T : ℕ) (f g H : Word) :
    reword (encInst e h T f g H)=encInst ((precision h)^2) (precision h) T f g H := by
  simp only [reword,encInst,List.append_assoc,ratRead_enc,pow_two]

theorem bounds (h : ℚ) (pos : 0<h) :
    0<precision h ∧ precision h≤1/200 ∧ precision h≤h^2/144 ∧ precision h≤h/144 := by
  unfold precision
  have hd : 0<200*((1+h)*(1+h)) := by positivity
  refine ⟨by positivity,(div_le_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩ <;>
    nlinarith [sq_nonneg h, mul_pos pos (sq_pos_of_pos pos), sq_nonneg (h*h)]

theorem rewordP : Automatic.Poly reword := by
  have a := Automatic.Poly.comp (f:=ratRead) ratReadP (Automatic.Poly.comp Automatic.Poly.snd ratReadP)
  have h := Automatic.Poly.comp Automatic.Poly.fst a
  let ad {f g : Word → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :=
    Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1+p.2) Automatic.Poly.rat_add (Automatic.Poly.pair hf hg)
  let mu {f g : Word → ℚ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :=
    Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1*p.2) Automatic.Poly.rat_mul (Automatic.Poly.pair hf hg)
  let cat {f g : Word → Word} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :=
    Automatic.Poly.comp (f:=fun p : Word × Word => p.1++p.2) Automatic.Poly.list_append (Automatic.Poly.pair hf hg)
  have one := ad (Automatic.Poly.const 1) h
  have q := Automatic.Poly.comp (f:=fun p : ℚ × ℚ => p.1/p.2) Automatic.Poly.rat_div
    (Automatic.Poly.pair (mu h h) (mu (Automatic.Poly.const 200) (mu one one)))
  have tail : Automatic.Poly (fun w : Word => (ratRead (ratRead w).2).2) := Automatic.Poly.comp (f := Prod.snd (α := ℚ) (β := Word)) Automatic.Poly.snd a
  exact cat (Automatic.Poly.comp (f:=encRat) encRatP (mu q q)) (cat (Automatic.Poly.comp (f:=encRat) encRatP q) tail)

theorem reword_cook : CookPvsNP.PolyTimeComputable reword := by
  let P : PolyProgram id id reword := (BooleanLists.packProgram.comp rewordP.program).comp BooleanLists.unpackProgram
  obtain ⟨F,ok,eq⟩ := MetricRuntime.cook_of_program P
  exact (show F=reword from funext eq) ▸ ok

private structure Raw where
  bits : Word
private instance : Automatic.Coding Raw := ⟨Raw.bits⟩
theorem decoder : ∃ V : List (Option (Bool ⊕ Bool)) → Word, CookPvsNP.PolyTimeComputable V ∧
    ∀ s t, V (LocalDescent.tag s t)=t := by
  have hw : Automatic.Poly Raw.mk := ⟨⟨BooleanLists.unpackProgram.machine,BooleanLists.unpackProgram.time,BooleanLists.unpackProgram.outputs⟩⟩
  exact TaggedVerifier.realizes_pair (fun u => Raw.mk u.2) (Automatic.Poly.comp (f:=Raw.mk) hw Automatic.Poly.snd)
end ConstrSOSP.Thm51Wire


end

section
namespace ConstrSOSP.Thm51Wire
open CardinalMatching Matrix
abbrev V2 := Fin 2 → ℝ
abbrev H2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Condition := ℝ → ℝ → V2 → V2 → H2 → Prop

theorem tighten_reduction (K : ℕ) (P : Condition)
    (transfer : ∀ (q e h : ℝ) (x g : V2) (H : H2), 0<q → q≤1/200 →
      q≤e/144 → q≤h/144 →
      (IsApproxKKT boxA boxB 1 e x g → ∀ i, 1/12 ≤ x i ∧ x i ≤ 11/12) →
      P (q^2) q x g H → IsSOSP boxA boxB e h x g H) :
    SearchReduces (InteriorSospBox K) (BoxProblem K P) := by
  obtain ⟨dec,poly,out⟩ := decoder
  refine ⟨reword,dec,reword_cook,poly,?_⟩
  rintro s ⟨e,h,T,cf,cg,cH,rfl,ep,hp,sq,eval,reg,margin⟩
  let q := precision h
  obtain ⟨qp,qc,qg,qh⟩ := bounds h hp
  rw [sq] at qg
  have qs : q^2≤e := by
    have t : 0≤q*(1-q) := mul_nonneg qp.le (by dsimp [q]; linarith)
    change q ≤ e/144 at qg
    nlinarith
  rw [reword_eq]
  constructor
  · refine ⟨q^2,q,T,cf,cg,cH,rfl,pow_pos qp _,qp,rfl,eval,reg,?_⟩
    intro x hx v g H ev hk
    apply margin x hx v g H ev
    obtain ⟨hf,w,proj,bd⟩ := hk
    exact ⟨hf,w,proj,bd.trans (by exact_mod_cast qs)⟩
  · rintro t ⟨u,v,U,f,g,j,x,val,grad,H,eq,word,ev,station⟩
    obtain ⟨hu,hv,hU,hf,hg,hj⟩ := inst_inj eq.symm
    subst u; subst v; subst U; subst f; subst g; subst j
    change (InteriorSospBox K).answer _ (dec (Supplement.LocalDescent.tag _ t))
    rw [out]
    refine ⟨e,h,T,cf,cg,cH,x,val,grad,H,rfl,word,ev,?_⟩
    apply transfer (q:ℝ) e h _ _ _
    · exact_mod_cast qp
    · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 qc
    · exact_mod_cast qg
    · exact_mod_cast qh
    · intro kkt
      exact margin x kkt.1 val grad H ev kkt
    · exact_mod_cast station
end ConstrSOSP.Thm51Wire



end

section

namespace ConstrSOSP.Thm51Geom

private lemma boxRect (z : Fin 2 → ℝ) :
    z ∈ Poly boxA boxB ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  change (∀ j, boxA j ⬝ᵥ z ≤ boxB j) ↔ _
  simp [Fin.forall_fin_succ, dotProduct, Fin.sum_univ_two, boxA, boxB]; tauto

theorem boxXRho {x : Fin 2 → ℝ}
    (hm : ∀ i, (1/12 : ℝ) ≤ x i ∧ x i ≤ 11/12) :
    x ∈ XRho boxA boxB (1/12 : ℝ) := by
  refine ⟨(boxRect _).2 (fun i => ⟨by linarith [(hm i).1], by linarith [(hm i).2]⟩), ?_⟩
  intro y hy
  apply (boxRect _).2
  intro i
  have hs : (y i - x i)^2 ≤ ∑ j, (y j - x j)^2 :=
    Finset.single_le_sum (f := fun j : Fin 2 => (y j - x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hd : |y i - x i| ≤ ApproxVI.euclNorm (y-x) := by
    simpa [ApproxVI.euclNorm, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs
  have hp := abs_lt.mp (hd.trans_lt hy)
  constructor <;> linarith [(hm i).1, (hm i).2]

theorem boxFull : (interior (Poly boxA boxB)).Nonempty := by
  let x : Fin 2 → ℝ := fun _ => 1/2
  have hm : ∀ i, (1/12 : ℝ) ≤ x i ∧ x i ≤ 11/12 := by intro i; norm_num [x]
  have hx := boxXRho hm
  let U := {y : Fin 2 → ℝ | ApproxVI.euclNorm (y - x) < 1/12}
  have hU : IsOpen U := by
    apply isOpen_lt _ continuous_const
    unfold ApproxVI.euclNorm
    fun_prop
  have hmem : x ∈ U := by norm_num [U, ApproxVI.euclNorm]
  exact ⟨x, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hmem) hx.2)⟩

theorem one_transfer {x g : Fin 2 → ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ}
    {a h a' h' : ℝ}
    (ha' : 0 < a') (hh' : 0 < h') (hsmall : a' < 1/12)
    (ha : a' ≤ a) (hh : h' ≤ h)
    (margin : IsApproxKKT boxA boxB 1 a x g → ∀ i, (1/12 : ℝ) ≤ x i ∧ x i ≤ 11/12)
    (h1 : IsSOSP1 boxA boxB 1 a' h' x g H) : IsSOSP boxA boxB a h x g H := by
  obtain ⟨w, hp, hd⟩ := h1.2.1
  have hm := margin ⟨h1.1, w, hp, hd.trans ha⟩
  have hs := (lemma_B_3 boxA boxB boxFull (1/12) ⟨by norm_num, by norm_num⟩ x g H
    (boxXRho hm)).2.1 1 a' h' zero_lt_one ha' hh' (by simpa using hsmall) h1
  exact ⟨hs.1, hs.2.1.trans ha, fun v hv => (neg_le_neg hh).trans (hs.2.2 v hv)⟩

theorem sosp1Interior {x g : Fin 2 → ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ}
    {q eG eH : ℝ} (hq : 0 < q) (hcap : q ≤ 1 / 200) (hG : q ≤ eG / 144)
    (hH : q ≤ eH / 144)
    (margin : IsApproxKKT boxA boxB 1 eG x g → ∀ i, (1/12 : ℝ) ≤ x i ∧ x i ≤ 11/12)
    (hs : IsSOSP1 boxA boxB 1 (q^2) q x g H) : IsSOSP boxA boxB eG eH x g H := by
  have hq1 : q ≤ 1 := by linarith
  have hqq : q^2 ≤ q := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1)]
  exact one_transfer (sq_pos_of_pos hq) hq (by linarith) (by linarith) (by linarith) margin hs

end ConstrSOSP.Thm51Geom


end

section

namespace ConstrSOSP

private theorem generic_box_iff (z : Fin 2 → ℝ) :
    z ∈ Poly boxA boxB ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  change (∀ j, boxA j ⬝ᵥ z ≤ boxB j) ↔ _
  simp [Fin.forall_fin_succ, dotProduct, Fin.sum_univ_two, boxA, boxB]
  tauto

private noncomputable def generic_clip (t : ℝ) := max 0 (min t 1)

private theorem generic_clip_bounds (t : ℝ) : 0 ≤ generic_clip t ∧ generic_clip t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem generic_clip_sq {y t : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    (generic_clip t - t)^2 ≤ (y - t)^2 := by
  by_cases hl : t ≤ 0
  · have ht : t ≤ 1 := by linarith
    simp only [generic_clip,min_eq_left ht,max_eq_left hl,zero_sub,neg_sq]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy.1 hl, sq_nonneg y]
  by_cases hu : 1 ≤ t
  · simp only [generic_clip,min_eq_right hu,max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hu),sq_nonneg (1-y)]
  simp [generic_clip,min_eq_left (le_of_not_ge hu),max_eq_right (le_of_not_ge hl),sq_nonneg]

private theorem generic_clip_descent {x g : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    (generic_clip (x-g)-x)^2 ≤ -(g*(generic_clip (x-g)-x)) := by
  by_cases hl : x-g ≤ 0
  · have ht : x-g ≤ 1 := by linarith
    simp only [generic_clip,min_eq_left ht,max_eq_left hl,zero_sub,neg_sq]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.1 hl]
  by_cases hu : 1 ≤ x-g
  · simp only [generic_clip,min_eq_right hu,max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu)]
  simp only [generic_clip,min_eq_left (le_of_not_ge hu),max_eq_right (le_of_not_ge hl)]
  ring_nf
  rfl

theorem generic_sosp2_kkt {x g : Fin 2 → ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ} {q eG : ℝ}
    (hq : 0 < q) (hsmall : q ≤ eG / 144) (hs : IsSOSP2 boxA boxB (q^2) q x g H) :
    IsApproxKKT boxA boxB 1 eG x g := by
  let w := fun i => generic_clip (x i-g i)
  have hx := (generic_box_iff x).mp hs.1
  have hw (i) := generic_clip_bounds (x i-g i)
  have hproj : IsProj (Poly boxA boxB) (x-g) w := by
    refine ⟨(generic_box_iff w).mpr hw, fun y hy => ?_⟩
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    exact fun i _ => generic_clip_sq ((generic_box_iff y).mp hy i)
  have hd (i : Fin 2) : (w i - x i)^2 ≤ q^2 := by
    let s : Fin 2 → ℝ := Pi.single i (w i-x i)
    have hfeas : x+s ∈ Poly boxA boxB := by
      apply (generic_box_iff _).mpr
      intro j
      by_cases h : j=i
      · subst j
        simpa [s] using hw i
      · simpa [s,Pi.single_eq_of_ne h] using hx j
    have hsNorm : ApproxVI.euclNorm s ≤ 1 := by
      have hsAbs : |w i-x i| ≤ 1 := by
        have hp : 0 ≤ w i ∧ w i ≤ 1 := hw i
        have hxi := hx i
        rw [abs_le]
        constructor <;> linarith
      fin_cases i <;> simpa [s,ApproxVI.euclNorm,Fin.sum_univ_two,Real.sqrt_sq_eq_abs] using hsAbs
    have hdot := (hs.2 s hfeas hsNorm).1
    have hdot' : -(q^2) ≤ g i*(w i-x i) := by
      fin_cases i <;> simpa [s,dotProduct,Fin.sum_univ_two] using hdot
    have hdes : (w i-x i)^2 ≤ -(g i*(w i-x i)) := generic_clip_descent (hx i)
    linarith
  refine ⟨hs.1,w,by simpa only [inv_one,one_smul] using hproj,?_⟩
  rw [one_mul,ApproxVI.euclNorm,Fin.sum_univ_two,Real.sqrt_le_iff]
  have hE : 2*q ≤ eG := by linarith
  refine ⟨by linarith,?_⟩
  simp only [Pi.sub_apply]
  nlinarith [hd 0,hd 1,sq_nonneg q,mul_nonneg (sub_nonneg.mpr hE) (show 0 ≤ eG+2*q by linarith)]

end ConstrSOSP

end

section
namespace ConstrSOSP.Thm51Geom

theorem sosp2Interior {x g : Fin 2 → ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ}
    {q eG eH : ℝ} (hq : 0 < q) (hcap : q ≤ 1 / 200) (hG : q ≤ eG / 144)
    (hH : q ≤ eH / 144)
    (margin : IsApproxKKT boxA boxB 1 eG x g →
      ∀ i, (1/12 : ℝ) ≤ x i ∧ x i ≤ 11/12)
    (hs : IsSOSP2 boxA boxB (q^2) q x g H) :
    IsSOSP boxA boxB eG eH x g H := by
  have hx := boxXRho (margin (generic_sosp2_kkt hq hG hs))
  have hstat := ((lemma_B_3 boxA boxB boxFull (1/12) (by norm_num) x g H hx).1
    (q^2) q (sq_pos_of_pos hq) hq hs).2.1
  obtain ⟨hinterior, hgrad, hcurv⟩ := hstat
  refine ⟨hinterior, hgrad.trans ?_, fun v hv => le_trans ?_ (hcurv v hv)⟩
  · have hq1 : q ≤ 1 := by linarith
    have hqq : q^2 ≤ q := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1)]
    linarith
  · norm_num at *
    linarith

end ConstrSOSP.Thm51Geom
end

section
open ConstrSOSP CardinalMatching in
theorem solution : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ Q : TetrisHard.Rows.SearchProblem,
  SearchReduces Q LocalOpt → SearchReduces Q (InteriorSospBox K) ∧ SearchReduces Q (Sosp1Box K) ∧ SearchReduces Q (Sosp2Box K) := by
  obtain ⟨K0,h⟩ := corollary_5_6
  refine ⟨K0,fun K hk Q hQ => ?_⟩
  obtain ⟨red,dec,hr,hd,hc,_⟩ := h K hk
  have init : SearchReduces Q (InteriorSospBox K) := searchReduces_trans _ _ _ (searchReduces_trans _ _ _ hQ iter_pls_complete.1) ⟨red,dec,hr,hd,hc⟩
  refine ⟨init,searchReduces_trans _ _ _ init ?_,searchReduces_trans _ _ _ init ?_⟩
  · apply Thm51Wire.tighten_reduction K (fun a h x g H => IsSOSP1 boxA boxB 1 a h x g H)
    exact fun _ _ _ _ _ _ hq hc hg hh hm hs => Thm51Geom.sosp1Interior hq hc hg hh hm hs
  · apply Thm51Wire.tighten_reduction K (fun a h x g H => IsSOSP2 boxA boxB a h x g H)
    exact fun _ _ _ _ _ _ hq hc hg hh hm hs => Thm51Geom.sosp2Interior hq hc hg hh hm hs


end
