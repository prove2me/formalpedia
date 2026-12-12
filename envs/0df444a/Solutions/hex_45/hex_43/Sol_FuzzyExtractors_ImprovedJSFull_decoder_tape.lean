-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.decoder_tape
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T05:00:44.854158+00:00
-- url     : https://prove2.me/submissions/c5225c54-9bbc-433f-b913-45d4c87072a9

import Mathlib
import Theorems.hex_fe.hex_75.Thm_FuzzyExtractors_ImprovedJSFull_lasVegas_transfer
import Theorems.hex_e9.hex_6a.Thm_FuzzyExtractors_ImprovedJSFull_uniform_interpolation
import Theorems.hex_5d.hex_ca.Thm_FuzzyExtractors_ImprovedJSFull_uniform_roots
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FuzzyBits
open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS
open Turing.MultiTapeTM
open ComputableTidilyInPolyTime
open Uniform
abbrev B := List Bits
abbrev encB := encList encBits
variable {γ : Type} {E : γ ↪ List Bool}


def chunk (w : ℕ) (x : Bits) (i : ℕ) := (x.drop (i*w)).take w
def param (x : Bits) := ((x.drop (x.idxOf false + 1)).take (x.idxOf false))
def next (x : Bits) := x.drop (x.idxOf false + 1 + x.idxOf false)
def val (x : Bits) := ofBits (param x)
def limitVal (x : Bits) (c : ℕ) := min c (val x)
def primeWidth (p : ℕ) := (p - 1).size
def parseD (x : Bits) : D :=
  (val x,limitVal (next x) x.length,primeWidth (val x),param (next (next x)))
def chunks (s w : ℕ) (x : Bits) := (List.range s).map (chunk w x)
@[fun_prop] lemma pt_idx {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => (x a).idxOf false) E encUnary :=
  idxOfWithInput (bitsToList.comp hx) (const _)
@[fun_prop] lemma pt_param {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => param (x a)) E encBits := by
  unfold param; fun_prop
@[fun_prop] lemma pt_next {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => next (x a)) E encBits := by
  unfold next; fun_prop
@[fun_prop] lemma pt_val {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => val (x a)) E encNat :=
  bitsToNat.comp (pt_param hx)
@[fun_prop] lemma pt_limitVal {x : γ → Bits} {c : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x E encBits)
    (hc : ComputableTidilyInPolyTime c E encUnary) :
    ComputableTidilyInPolyTime (fun a => limitVal (x a) (c a)) E encUnary :=
  (ComputableInPolyTime.binary_min_unary' (.of_tidy hc) (.of_tidy (pt_val hx))).tidy
@[fun_prop] lemma pt_width {p : γ → ℕ}
    (hp : ComputableTidilyInPolyTime p E encNat) :
    ComputableTidilyInPolyTime (fun a => primeWidth (p a)) E encUnary :=
  ComputableInPolyTime.binary_size.tidy.comp (binary_sub' hp (const 1))
@[fun_prop] lemma pt_parseD {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => parseD (x a)) E encD := by
  exact (pt_val hx).prod ((pt_limitVal (pt_next hx) (length_bits.comp hx)).prod
    ((pt_width (pt_val hx)).prod (pt_param (pt_next (pt_next hx)))))
@[fun_prop] lemma pt_chunks {s w : γ → ℕ} {x : γ → Bits}
    (hs : ComputableTidilyInPolyTime s E encUnary)
    (hw : ComputableTidilyInPolyTime w E encUnary)
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => chunks (s a) (w a) (x a)) E encB := by
  apply mapWithInput (encA := encUnary) (f := fun a i => chunk (w a) (x a) i)
    (list := fun a => List.range (s a)) (ComputableTidilyInPolyTime.range.comp hs)
  unfold chunk; fun_prop

lemma decode (w x : ℕ) (h : x < 2^w) : ofBits (fixedBits w x) = x := by
  have hp (l : Bits) (i : ℕ) : (ofBits l).testBit i = l.getI i := by
    induction l generalizing i with
    | nil =>
      change Nat.testBit 0 i = false
      simp
    | cons b l ih =>
      change (Nat.bit b (ofBits l)).testBit i = _
      cases i with
      | zero => rw [Nat.testBit_bit_zero]; rfl
      | succ i => rw [Nat.testBit_bit_succ,ih,List.getI_cons_succ]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hp]
  by_cases hi : i < w
  · rw [List.getI_eq_getElem _ (by simp [fixedBits,hi])]
    simp [fixedBits]
  · rw [List.getI_eq_default _ (by simp [fixedBits]; omega),
      Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

lemma dec_nat (x : ℕ) : ofBits (natBits x) = x :=
  decode _ _ (Nat.le_pow_clog (by decide : 1 < 2) (x+1))

lemma width_eq (p : ℕ) (hp : 1 < p) : primeWidth p = Nat.clog 2 p := by
  unfold primeWidth
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by decide : 1 < 2) p
    omega
  · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self (p-1); omega)

lemma head_idx (n : ℕ) (xs : Bits) :
    (List.replicate n true ++ false :: xs).idxOf false = n := by
  induction n <;> simp [List.replicate_succ, *]

lemma param_pack (a : Bits) (l : List Bits) : param (pack (a :: l)) = a := by
  simp only [param,pack,List.flatMap_cons,List.append_assoc,List.cons_append,head_idx]
  rw [← List.drop_drop, List.drop_append_of_le_length (by simp)]
  simp

lemma next_pack (a : Bits) (l : List Bits) : next (pack (a :: l)) = pack l := by
  simp only [next,pack,List.flatMap_cons,List.append_assoc,List.cons_append,head_idx]
  rw [← List.drop_drop,← List.drop_drop,List.drop_append_of_le_length (by simp)]
  simp

lemma chunk_flat {α : Type} (f : α → Bits) (l : List α) (w : ℕ)
    (hw : ∀ x, (f x).length = w) (i : ℕ) (hi : i < l.length) :
    chunk w (l.flatMap f) i = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [chunk,zero_mul,List.drop_zero,List.flatMap_cons,List.getElem_cons_zero]
      simp [hw]
    | succ i =>
      simp only [chunk,List.flatMap_cons,Nat.succ_mul,Nat.add_comm (i*w),List.getElem_cons_succ]
      rw [← List.drop_drop]
      rw [show (f a ++ l.flatMap f).drop w = l.flatMap f by simp [hw]]
      exact ih i (by simpa using hi)

lemma chunks_flat {α : Type} (f : α → Bits) (l : List α) (w : ℕ)
    (hw : ∀ x, (f x).length = w) :
    chunks l.length w (l.flatMap f) = l.map f := by
  apply List.ext_getElem
  · simp [chunks]
  · intro i hi hj
    simp only [chunks,List.getElem_map,List.getElem_range]
    exact chunk_flat _ _ _ hw i (by simpa using hj)

variable {F : Type} [Field F] [Fintype F] (P : Presentation F)

def spec : D :=
  (P.p,P.k,P.digitWidth,
    (List.ofFn P.coefficients).flatMap fun j => fixedBits P.digitWidth j.val)

lemma elen (x : F) : (P.encodeElement x).length = P.k * P.digitWidth := by
  simp [Presentation.encodeElement,List.length_flatMap,fixedBits,Function.comp_def,List.ofFn_const]

lemma desc_len :
    P.encode.length = 2*((natBits P.p).length + (natBits P.k).length +
      (P.k+1)*P.digitWidth) + 3 := by
  simp [Presentation.encode,pack,List.length_flatMap,fixedBits,Function.comp_def,List.ofFn_const]
  ring

lemma encList_len (l : List F) : (P.encodeList l).length = l.length*(P.k*P.digitWidth) := by
  simp [Presentation.encodeList,List.length_flatMap,elen]
lemma desc_parse : parseD P.encode = spec P := by
  have hk : P.k ≤ P.encode.length := by
    rw [desc_len]
    have h : 0 < P.digitWidth := Nat.clog_pos (by decide : 1 < 2) P.prime.one_lt
    have h1 := Nat.le_mul_of_pos_right (P.k+1) h
    omega
  rw [parseD,limitVal,min_eq_right (show val (next P.encode) ≤ P.encode.length by
    simpa only [Presentation.encode,next_pack,val,param_pack,dec_nat] using hk)]
  simp only [spec,val,Presentation.encode,next_pack,param_pack,dec_nat,width_eq _ P.prime.one_lt,
    Presentation.digitWidth]

lemma natLen (n : ℕ) : (FuzzyExtractors.ImprovedJSFull.natBits n).length ≤ n := by
  simp only [FuzzyExtractors.ImprovedJSFull.natBits,fixedBits,List.length_ofFn]
  exact Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2))

lemma bits_len (s t : ℕ) (l : List F) (a : Fin t → F) :
    (P.recoveryInput s t l a).length =
      2*(P.encode.length+(natBits s).length+(natBits t).length+
        l.length*(P.k*P.digitWidth)+t*(P.k*P.digitWidth))+5 := by
  simp [Presentation.recoveryInput,Presentation.encodeSketch,pack,encList_len]
  ring

lemma input_len_bound (s t : ℕ) (l : List F) (a : Fin t → F) (hl : l.length = s) :
    (P.recoveryInput s t l a).length+1 ≤ 40 * (1+s+t+P.universeBits)^3 := by
  have h2 : 1 < 2 := by decide
  have hu : P.p ^ P.k ≤ 2 ^ P.universeBits := Nat.le_pow_clog h2 _
  have hk : P.k ≤ P.universeBits :=
    (Nat.pow_le_pow_iff_right h2).mp ((Nat.pow_le_pow_left P.prime.one_lt _).trans hu)
  have hw : P.digitWidth ≤ P.universeBits :=
    Nat.clog_le_of_le_pow ((Nat.le_pow P.positiveDegree).trans hu)
  have hp : (FuzzyExtractors.ImprovedJSFull.natBits P.p).length ≤ P.universeBits + 1 := by
    simp only [FuzzyExtractors.ImprovedJSFull.natBits,fixedBits,List.length_ofFn]
    apply Nat.clog_le_of_le_pow
    have := (Nat.le_pow (a := P.p) P.positiveDegree).trans hu
    rw [pow_succ]
    have := P.prime.one_lt
    omega
  rw [bits_len,desc_len,hl]
  let m := 1+s+t+P.universeBits
  have hm : 1 ≤ m := by unfold m; omega
  have hpk := natLen P.k
  have hs := natLen s
  have ht := natLen t
  have h' : (P.k+1)*P.digitWidth ≤ m*m := by unfold m; apply Nat.mul_le_mul <;> omega
  have h'' : s*(P.k*P.digitWidth) ≤ m*(m*m) := by unfold m; apply Nat.mul_le_mul <;> (try apply Nat.mul_le_mul) <;> omega
  have hj : t*(P.k*P.digitWidth) ≤ m*(m*m) := by unfold m; apply Nat.mul_le_mul <;> (try apply Nat.mul_le_mul) <;> omega
  have he : m*m ≤ m*(m*m) := Nat.le_mul_of_pos_left _ hm
  have hf : m ≤ m*m := Nat.le_mul_of_pos_left _ hm
  rw [show (1+s+t+P.universeBits)^3 = m*(m*m) by unfold m;ring]
  unfold m at *
  omega

abbrev Data := D × ℕ × B × B
abbrev encData := encPair encD (encPair encUnary (encPair encB encB))
abbrev Interp := D × B × B → B
abbrev Root := D × B × ℕ × Bits → Bool × B
abbrev Ipt (i : Interp) :=
  ComputableTidilyInPolyTime i (encPair encD (encPair encB encB)) encB
abbrev Rpt (r : Root) :=
  ComputableTidilyInPolyTime r (encPair encD (encPair encB (encPair encUnary encBits))) (encPair encBool encB)

def parse (x : Bits) : Data :=
  let d := parseD (param x)
  let s := limitVal (next x) x.length
  let t := limitVal (next (next x)) x.length
  let w := d.2.1*d.2.2.1
  let xs := chunks s w (param (next (next (next x))))
  let ys := chunks t w (param (next (next (next (next x)))))
  (d,s,xs,ys)

def seeds (s n : ℕ) := 80*(s+1)*(s+1)*(n.size+n.size)

def budget (x : Bits) :=
  let d := parse x
  seeds d.2.1 (d.1.1 ^ d.1.2.1)

def attempt (i : Interp) (r : Root) (x : Bits × Bits) : Option Bits :=
  let z := parse x.1
  let p := i (z.1,z.2.2)
  let t := r (z.1,p,z.2.1,x.2)
  if t.1 then some ((if t.2.length = z.2.1 then t.2 else z.2.2.1).flatten) else none

lemma pt_parse : ComputableTidilyInPolyTime parse encBits encData := by
  have hx : ComputableTidilyInPolyTime (fun x : Bits => x) encBits encBits := id'
  have hd := pt_parseD (pt_param hx)
  have hs := pt_limitVal (pt_next hx) length_bits
  have ht := pt_limitVal (pt_next (pt_next hx)) length_bits
  have hw : ComputableTidilyInPolyTime (fun x => (parseD (param x)).2.1 * (parseD (param x)).2.2.1)
      encBits encUnary := unary_mul.comp (hd.snd'.fst'.prod hd.snd'.snd'.fst')
  have hz := pt_next (pt_next (pt_next hx))
  exact hd.prod (hs.prod ((pt_chunks hs hw (pt_param hz)).prod (pt_chunks ht hw (pt_param (pt_next hz)))))

lemma pt_budget : ComputableInPolyTime budget encBits encUnary := by
  have hd := pt_parse.fst'
  have hs := pt_parse.snd'.fst'
  have hn := binary_pow.comp (hd.fst'.prod hd.snd'.fst')
  have hb := ComputableInPolyTime.binary_size.tidy.comp hn
  have h := unary_add.comp (hs.prod (const 1))
  have hu := unary_mul.comp ((unary_mul.comp ((const 80).prod h)).prod h)
  exact .of_tidy (unary_mul.comp (hu.prod (unary_add.comp (hb.prod hb))))

lemma pt_attempt {i : Interp} {r : Root} (hi : Ipt i) (hr : Rpt r) :
    ComputableInPolyTime (attempt i r) (encPair encBits encBits) (encOption encBits) := by
  have hx := pt_parse.comp (fst encBits encBits)
  have hp := hi.comp (hx.fst'.prod hx.snd'.snd')
  have ht := hr.comp (hx.fst'.prod (hp.prod (hx.snd'.fst'.prod (snd _ _))))
  have hl := (length encBits (encL := encB)).comp ht.snd'
  have hv := ite_decide (condition := fun x : Bits × Bits =>
      (r ((parse x.1).1,i ((parse x.1).1,(parse x.1).2.2),(parse x.1).2.1,x.2)).2.length =
        (parse x.1).2.1)
    ((decide_eq encUnary).comp (hl.prod hx.snd'.fst')) ht.snd' hx.snd'.snd'.fst'
  exact .of_tidy (ht.fst'.ite' ((optionSome encBits).comp (bitsFlatten hv)) (const none))

lemma parse_ok (s t : ℕ) (ht : t ≤ s) (l : List F) (hl : l.length = s) (a : Fin t → F) :
    parse (P.recoveryInput s t l a) =
      (spec P,s,l.map P.encodeElement,(List.ofFn a).map P.encodeElement) := by
  have hs : s ≤ (P.recoveryInput s t l a).length := by
    have hw : 0 < P.digitWidth := Nat.clog_pos (by decide : 1 < 2) P.prime.one_lt
    have h := Nat.le_mul_of_pos_right s (Nat.mul_pos P.positiveDegree hw)
    rw [bits_len,hl]
    omega
  have hc : chunks s (P.k*P.digitWidth) (P.encodeList l) = l.map P.encodeElement :=
    hl ▸ chunks_flat P.encodeElement l _ (elen P)
  have hca : chunks t (P.k*P.digitWidth) (P.encodeSketch a) = (List.ofFn a).map P.encodeElement := by
    simpa [Presentation.encodeSketch,Presentation.encodeList] using
      chunks_flat P.encodeElement (List.ofFn a) _ (elen P)
  have hs' := ht.trans hs
  unfold Presentation.recoveryInput at hs hs'
  simp only [parse,Presentation.recoveryInput,param_pack,desc_parse,limitVal,val,next_pack,
    dec_nat,min_eq_right hs,min_eq_right hs']
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext hc hca))

lemma budget_ok (s t : ℕ) (ht : t ≤ s) (l : List F) (hl : l.length = s) (a : Fin t → F) :
    budget (P.recoveryInput s t l a) = seeds s (Fintype.card F) := by
  rw [budget,parse_ok P s t ht l hl a,P.cardinality]
  rfl

def emit (s : ℕ) (l : List F) (t : Bool × List F) : Option Bits :=
  if t.1 then some (P.encodeList (if t.2.length = s then t.2 else l)) else none

lemma attempt_ok (s t : ℕ) (ht : t ≤ s) (l : List F) (hl : l.length = s) (a : Fin t → F)
    (i : Interp) (r : Root) (p : B)
    (hi : i (spec P,l.map P.encodeElement,(List.ofFn a).map P.encodeElement) = p)
    (u : Bits → Bool × List F)
    (hr : ∀ v, r (spec P,p,s,v) = ((u v).1,(u v).2.map P.encodeElement)) :
    ∀ v, attempt i r (P.recoveryInput s t l a,v) = emit P s l (u v) := by
  intro v
  simp only [attempt,parse_ok P s t ht l hl a,hi,hr,List.length_map,emit]
  split
  · split <;> simp [Presentation.encodeList,List.flatMap_def]
  · rfl

lemma rate (s t : ℕ) (l : List F) (a : Fin t → F) (u : Bits → Bool × List F)
    (i : Interp) (r : Root)
    (he : ∀ v, attempt i r (P.recoveryInput s t l a,v) = emit P s l (u v))
    (n : ℕ)
    (hu : (∑ v : Fin n → Bool, if (u (List.ofFn v)).1 = false then (1:ℝ) else 0) / (2:ℝ)^n ≤ 1/2) :
    (∑ v : Fin n → Bool, if attempt i r (P.recoveryInput s t l a,List.ofFn v) = none then (1:ℝ) else 0) /
        (2:ℝ)^n ≤ 1/2 := by
  refine le_trans (le_of_eq (congrArg (fun z : ℝ => z / (2:ℝ)^n) ?_)) hu
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [he,emit]
  cases (u (List.ofFn v)).1 <;> simp

open Polynomial
variable [DecidableEq F]

lemma result {s t : ℕ} {l : List F} {w : SDifS F s} (hw : Represents l w) (a : Fin t → F)
    (p : F[X])
    (hs : ((¬ ∃ low, Step3Cond s t a l.toFinset low) ∧ p = 0) ∨
       ∃ low, Step3Cond s t a l.toFinset low ∧ p = pHigh s t a - low)
    {out : Bits} (u : Bool × List F)
    (hu : u.1 = true → u.2.Nodup ∧ u.2.toFinset = p.roots.toFinset)
    (he : emit P s l u = some out) :
    ∃ (z : SDifS F s) (ys : List F), Represents ys z ∧ out = P.encodeList ys ∧
              DecoderRoots s t a w z := by
  have ht : u.1 = true := by
    by_contra h
    simp [emit,h] at he
  have ⟨hn,hr⟩ := hu ht
  have hc : u.2.length = p.roots.toFinset.card := by rw [← hr,List.toFinset_card_of_nodup hn]
  rw [hw.2] at hs
  rw [emit,if_pos ht,Option.some.injEq] at he
  by_cases hy : u.2.length = s
  · rw [if_pos hy] at he
    let z : SDifS F s := ⟨u.2.toFinset,(List.toFinset_card_of_nodup hn).trans hy⟩
    refine ⟨z,u.2,⟨hn,rfl⟩,he.symm,?_⟩
    rcases hs with ⟨hf,rfl⟩|⟨low,hl,hp⟩
    · left
      refine ⟨hf,Subtype.ext ?_⟩
      have h0 : s = 0 := hy.symm.trans (hc.trans (by simp))
      exact (Finset.card_eq_zero.mp (z.property.trans h0)).trans
        (Finset.card_eq_zero.mp (w.property.trans h0)).symm
    · rw [hp] at hr hc
      exact .inr ⟨low,hl,.inl ⟨hc.symm.trans hy,hr⟩⟩
  · rw [if_neg hy] at he
    refine ⟨w,l,hw,he.symm,?_⟩
    rcases hs with ⟨hf,_⟩|⟨low,hl,hp⟩
    · exact .inl ⟨hf,rfl⟩
    · rw [hp] at hc
      exact .inr ⟨low,hl,.inr ⟨fun h => hy (hc.trans h),rfl⟩⟩

end FuzzyBits

open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS FuzzyBits
open FuzzyExtractors.ImprovedJSFull.Uniform
theorem solution :
    ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P : Presentation F)
        (s t : ℕ), t ≤ s → s ≤ Fintype.card F →
        ∀ (r : SDifS F s) (xs : List F), Represents xs r → ∀ a : Fin t → F,
          expectedSteps A (P.recoveryInput s t xs a) ≤ timeBound C d s t P.universeBits ∧
          ∀ c j, firstHalt A (P.recoveryInput s t xs a) c j →
            ∃ (z : SDifS F s) (ys : List F), Represents ys z ∧
              readOutput (run A (P.recoveryInput s t xs a) c j) j = P.encodeList ys ∧
              DecoderRoots s t a r z := by
  obtain ⟨interp,⟨i,hi,hie⟩,hspec⟩ := uniform_interpolation
  obtain ⟨root,⟨r,hr,hre⟩,hroot⟩ := uniform_roots
  obtain ⟨A,C,d,hc,hat⟩ := lasVegas_transfer budget (attempt i r) pt_budget (pt_attempt hi hr)
  refine ⟨A,(C:ℝ)*40^d,3*d,by positivity,?_⟩
  intro K hK hF hD P s t ht _ w xs hxs a
  have hl : xs.length = s := by rw [← List.toFinset_card_of_nodup hxs.1,hxs.2,w.property]
  let W0 : W := ⟨K,hK,hF,hD,P⟩
  let p := interp W0 (xs,List.ofFn a)
  obtain ⟨hp,hs⟩ := hspec W0 s t ht xs hl hxs.1 a
  obtain ⟨hf,hout⟩ := hroot W0 p s hp
  let u (v : Bits) := root W0 (p,s,v)
  have he := attempt_ok P s t ht xs hl a i r (poly.code W0 p)
    (hie W0 (xs,List.ofFn a)) u (fun v => hre W0 (p,s,v))
  have hy : 0 < seeds s (Fintype.card K) := by
    have : 0 < (Fintype.card K).size := Nat.size_pos.mpr Fintype.card_pos
    unfold seeds;positivity
  specialize hat (P.recoveryInput s t xs a)
  rw [budget_ok P s t ht xs hl a] at hat
  obtain ⟨hbound,hcorrect⟩ := hat hy (rate P s t xs a u i r he _ hf)
  constructor
  · refine hbound.trans ?_
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hh := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (input_len_bound P s t xs a hl) d)
    rw [mul_pow,← mul_assoc,← pow_mul] at hh
    exact_mod_cast hh
  · intro c j hj
    obtain ⟨v,_,hv⟩ := hcorrect c j hj
    exact result P hxs a p hs (u v) (hout v) ((he v).symm.trans hv)
