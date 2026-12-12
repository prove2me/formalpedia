-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.uniform_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T04:46:33.95265+00:00
-- url     : https://prove2.me/submissions/db5695ca-5471-4887-b4e4-03b3dbfdfa05

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
set_option autoImplicit false
namespace FuzzyExtractors.ImprovedJSFull.Uniform
open Turing.MultiTapeTM Polynomial
section
variable {A B C : Format}
open ComputableTidilyInPolyTime

lemma EId (A : Format) : Eff A A (fun _ a => a) := ⟨_,snd _ _,fun _ _ => rfl⟩

lemma Eff.comp {g : ∀ w, B.val w → C.val w} {f : ∀ w, A.val w → B.val w}
    (hg : Eff B C g) (hf : Eff A B f) :
    Eff A C (fun w a => g w (f w a)) := by
  obtain ⟨g',hg',he⟩ := hg
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hg'.comp ((fst _ _).prod hf'),fun w a => ?_⟩
  simp [Function.comp,hf,he]

lemma Eff.pair {f : ∀ w, A.val w → B.val w} {g : ∀ w, A.val w → C.val w}
    (hf : Eff A B f) (hg : Eff A C g) : Eff A (B ⊗ₑ C) (fun w a => (f w a,g w a)) := by
  obtain ⟨g',hg',he⟩ := hg
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hf'.prod hg',fun w a => ?_⟩
  exact Prod.ext (hf _ _) (he _ _)

lemma Efst (A B : Format) : Eff (A ⊗ₑ B) A (fun _ a => a.1) :=
  ⟨_,(fst A.enc B.enc).comp (snd encD _),fun _ _ => rfl⟩

lemma Esnd (A B : Format) : Eff (A ⊗ₑ B) B (fun _ a => a.2) :=
  ⟨_,(snd A.enc B.enc).comp (snd encD _),fun _ _ => rfl⟩

lemma Eff.fst {f : ∀ w, A.val w → (B ⊗ₑ C).val w}
    (hf : Eff A (B ⊗ₑ C) f) : Eff A B (fun w a => (f w a).1) := (Efst B C).comp hf

lemma Eff.snd {f : ∀ w, A.val w → (B ⊗ₑ C).val w}
    (hf : Eff A (B ⊗ₑ C) f) : Eff A C (fun w a => (f w a).2) := (Esnd B C).comp hf


lemma Eff.congr {f g : ∀ w, A.val w → B.val w}
    (hf : Eff A B f) (e : ∀ w a, f w a = g w a) : Eff A B g := by
  rwa [funext fun w => funext (e w)] at hf

lemma Econst (A : Format) {α : Type} (e : α ↪ Bits) (x : α) :
    Eff A (raw e) (fun _ _ => x) := ⟨_,const x,fun _ _ => rfl⟩

lemma Eff.cond {f g : ∀ w, A.val w → B.val w} {p : ∀ w, A.val w → Bool}
    (hp : Eff A bit p) (hf : Eff A B f) (hg : Eff A B g) :
    Eff A B (fun w a => if p w a then f w a else g w a) := by
  obtain ⟨p',hp',he⟩ := hp
  obtain ⟨g',hg',hg⟩ := hg
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hp'.ite' hf' hg',fun w a => ?_⟩
  rw [he]
  change (if p w a then _ else _) = _
  split <;> simp_all

lemma Eff.len {f : ∀ w, A.val w → (lst B).val w}
    (hf : Eff A (lst B) f) : Eff A uN (fun w a => (f w a).length) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,(length B.enc (encL := encList B.enc)).comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,uN,raw]


lemma Eff.sized {f : ∀ w, A.val w → B.val w} (hf : Eff A B f) :
    Eff A uN (fun w a => size B w (f w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,(encoding_length B.enc).comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,size,uN,raw]

lemma Eff.map {l : ∀ w, A.val w → List (B.val w)} {f : ∀ w, A.val w → B.val w → C.val w}
    (hl : Eff A (lst B) l) (hf : Eff (A ⊗ₑ B) C (fun w z => f w z.1 z.2)) :
    Eff A (lst C) (fun w a => (l w a).map (f w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨f',hf',ef⟩ := hf
  let X := encPair encD A.enc
  have hx := ComputableTidilyInPolyTime.fst X B.enc
  have hu := (ComputableTidilyInPolyTime.fst encD A.enc).comp hx
  have hv := (ComputableTidilyInPolyTime.snd encD A.enc).comp hx
  have hy := ComputableTidilyInPolyTime.snd X B.enc
  refine ⟨_,mapWithInput (encA := B.enc) (encB := C.enc) (encIn := X)
    (f := fun q b => f' (q.1,q.2,b)) hl' (hf'.comp (hu.prod (hv.prod hy))),
    fun w a => ?_⟩
  rw [el]
  change ((l w a).map _).map _ = ((l w a).map _).map _
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun b _ => ef w (a,b)

lemma Eff.fold {l : ∀ w, A.val w → List (B.val w)} {i : ∀ w, A.val w → C.val w}
    {f : ∀ w, A.val w → C.val w → B.val w → C.val w}
    {b : ∀ w, A.val w → ℕ}
    (hl : Eff A (lst B) l) (hi : Eff A C i)
    (hf : Eff ((A ⊗ₑ C) ⊗ₑ B) C (fun w z => f w z.1.1 z.1.2 z.2))
    (hb : Eff A uN b)
    (hs : ∀ w a (xs : List (B.val w)), xs <+: l w a →
       size C w (xs.foldl (f w a) (i w a)) ≤ b w a) :
    Eff A C (fun w a => (l w a).foldl (f w a) (i w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨i',hi',ei⟩ := hi
  obtain ⟨f',hf',ef⟩ := hf
  obtain ⟨b',hb',eb⟩ := hb
  let X := encPair encD A.enc
  let Y := encPair (encPair X C.enc) B.enc
  let next (x : D × A.rep) (s : C.rep) (y : B.rep) := f' (x.1,(x.2,s),y)
  let step (x : D × A.rep) (s : C.rep) (y : B.rep) :=
    if (C.enc (next x s y)).length ≤ b' x then next x s y else i' x
  have hx := ((ComputableTidilyInPolyTime.fst X C.enc).comp (ComputableTidilyInPolyTime.fst _ B.enc))
  have hn : ComputableTidilyInPolyTime (fun z => next z.1.1 z.1.2 z.2) Y C.enc :=
    hf'.comp (((ComputableTidilyInPolyTime.fst _ _).comp hx).prod
      ((((ComputableTidilyInPolyTime.snd _ _).comp hx).prod ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.fst _ _))).prod (ComputableTidilyInPolyTime.snd _ _)))
  have hstep : ComputableTidilyInPolyTime (fun z => step z.1.1 z.1.2 z.2) Y C.enc :=
    ite_decide (condition := fun z => (C.enc (next z.1.1 z.1.2 z.2)).length ≤ b' z.1.1)
      (unary_le.comp (((encoding_length C.enc).comp hn).prod (hb'.comp hx))) hn (hi'.comp hx)
  refine ⟨_,foldlWith (encA := B.enc) (encL := encList B.enc) (step := step) id'
    hl' hi' hstep (hb'.polyBounded.add hi'.polyBounded_length) ?_,?_⟩
  · intro x j _
    generalize List.take j (l' x) = xs
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs y _ =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold step
      split <;> omega
  · intro w a
    rw [el,ei]
    change ((l w a).map _).foldl _ _ = _
    suffices hh : ∀ xs : List (B.val w), xs <+: l w a →
        (xs.map (B.code w)).foldl (step (descr w,A.code w a)) (C.code w (i w a)) =
          C.code w (xs.foldl (f w a) (i w a)) from hh _ (List.prefix_refl _)
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro; rfl
    | append_singleton xs y ih =>
      intro h
      rw [List.map_append,List.foldl_append,ih ((List.prefix_append _ _).trans h)]
      have he : next (descr w,A.code w a) (C.code w (xs.foldl (f w a) (i w a))) (B.code w y) =
          C.code w (f w a (xs.foldl (f w a) (i w a)) y) := ef w ((a,_),y)
      specialize hs w a _ h
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,size] at hs
      simp only [List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,step,he,eb]
      exact if_pos hs

lemma Eff.app {R S : Type} {r : R ↪ Bits} {s : S ↪ Bits}
    {f : ∀ w, A.val w → R} (hf : Eff A (raw r) f)
    {g : R → S} (hg : ComputableTidilyInPolyTime g r s) :
    Eff A (raw s) (fun w a => g (f w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hg.comp hf',fun w a => ?_⟩
  exact congrArg g (hf _ _)

lemma Eff.app2 {R S T : Type} {r : R ↪ Bits} {s : S ↪ Bits} {t : T ↪ Bits}
    {f : ∀ w, A.val w → R} {g : ∀ w, A.val w → S} (hf : Eff A (raw r) f)
    (hg : Eff A (raw s) g) {h : R × S → T} (hh : ComputableTidilyInPolyTime h (encPair r s) t) :
    Eff A (raw t) (fun w a => h (f w a,g w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  obtain ⟨g',hg',hg⟩ := hg
  refine ⟨_,hh.comp (hf'.prod hg'),fun w a => ?_⟩
  exact congrArg h (Prod.ext (hf _ _) (hg _ _))

lemma Eff.range {f : ∀ w, A.val w → ℕ} (hf : Eff A uN f) :
    Eff A (lst uN) (fun w a => List.range (f w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,ComputableTidilyInPolyTime.range.comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,uN,raw]

lemma Eff.rev {f : ∀ w, A.val w → List (B.val w)} (hf : Eff A (lst B) f) :
    Eff A (lst B) (fun w a => (f w a).reverse) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,(listReverse B.enc).comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,lst]

lemma Eff.bits {f : ∀ w, A.val w → ℕ} (hf : Eff A bN f) :
    Eff A (lst bit) (fun w a => (f w a).bits) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,bitsToList.comp (ComputableTidilyInPolyTime.natBits.comp hf'),fun w a => ?_⟩
  simp [Function.comp,hf,bit,raw,lst]

lemma Eff.get [Inhabited B.rep] {l : ∀ w, A.val w → List (B.val w)}
    {i : ∀ w, A.val w → ℕ} {d : ∀ w, A.val w → B.val w}
    (hl : Eff A (lst B) l) (hi : Eff A uN i) (hd : Eff A B d) :
    Eff A B (fun w a => (l w a).getD (i w a) (d w a)) := by
  have hp := hi.app2 hl.len unary_lt
  obtain ⟨p',hp',ep⟩ := hp
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨i',hi',ei⟩ := hi
  obtain ⟨d',hd',ed⟩ := hd
  have hv := (listGetD (encA := B.enc) (encL := encList B.enc) default).comp (hl'.prod hi')
  refine ⟨_,hp'.ite' hv hd',fun w a => ?_⟩
  simp only [Function.comp_apply,ep,el,ei,ed,lst,id_eq,decide_eq_true_eq]
  by_cases h : i w a < (l w a).length
  · simp [List.getD_eq_getElem?_getD,h]
  · simp [List.getD_eq_getElem?_getD,h]

lemma Eff.iter {n : ∀ w, A.val w → ℕ} {i : ∀ w, A.val w → C.val w}
    {f : ∀ w, A.val w → C.val w → C.val w}
    {b : ∀ w, A.val w → ℕ}
    (hn : Eff A uN n) (hi : Eff A C i)
    (hf : Eff (A ⊗ₑ C) C (fun w z => f w z.1 z.2))
    (hb : Eff A uN b)
    (hs : ∀ w a j, j ≤ n w a → size C w ((f w a)^[j] (i w a)) ≤ b w a) :
    Eff A C (fun w a => (f w a)^[n w a] (i w a)) := by
  have he (w : W) (a : A.val w) (xs : List ℕ) :
      xs.foldl (fun s _ => f w a s) (i w a) = (f w a)^[xs.length] (i w a) := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs y ih => simp [List.foldl_append,ih,Function.iterate_succ_apply']
  refine (hn.range.fold (f := fun w a s _ => f w a s) hi (hf.comp (Efst _ _)) hb ?_).congr ?_
  · intro w a xs h
    rw [he]
    exact hs _ _ _ (by simpa using h.length_le)
  · intro w a; rw [he,List.length_range]

lemma Ecard (A : Format) : Eff A bN (fun w _ => Fintype.card w.F) := by
  have hd := fst encD A.enc
  refine ⟨_,binary_pow.comp (hd.fst'.prod hd.snd'.fst'),fun w a => ?_⟩
  exact w.P.cardinality.symm

def width (w : W) := w.P.k*w.P.digitWidth
lemma Ewidth (A : Format) : Eff A uN (fun w _ => width w) := by
  have hd := fst encD A.enc
  exact ⟨_,unary_mul.comp (hd.snd'.fst'.prod hd.snd'.snd'.fst'),fun _ _ => rfl⟩

lemma size_elt (w : W) (a : w.F) : size elt w a = width w := by
  simp [size,elt,encBits,Presentation.encodeElement,List.length_flatMap,
    width,Function.comp_def,fixedBits]

lemma Eff.powAny {f : ∀ w, A.val w → B.val w} {n : ∀ w, A.val w → ℕ}
    {init : ∀ w, A.val w → B.val w} {step : ∀ w, A.val w → B.val w → Bool → B.val w}
    {res : ∀ w, A.val w → ℕ → B.val w} {b : ∀ w, A.val w → ℕ}
    (hn : Eff A bN n) (hi : Eff A B init)
    (hst : Eff ((A ⊗ₑ B) ⊗ₑ bit) B (fun w z => step w z.1.1 z.1.2 z.2))
    (hb : Eff A uN b)
    (hinit : ∀ w a, init w a = res w a 0)
    (hstep : ∀ w a i c, step w a (res w a i) c = res w a (Nat.bit c i))
    (hs : ∀ w a j, size B w (res w a j) ≤ b w a)
    (hf : ∀ w a, res w a (n w a) = f w a) : Eff A B f := by
  have he (w : W) (a : A.val w) (xs : List Bool) :
      xs.foldl (step w a) (init w a) = res w a (ofBits xs.reverse) := by
    induction xs using List.reverseRecOn with
    | nil => exact hinit _ _
    | append_singleton xs y ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,hstep,List.reverse_append]
      rfl
  refine (hn.bits.rev.fold (f := step) hi hst hb ?_).congr ?_
  · intro w a xs _
    rw [he]; exact hs _ _ _
  · intro w a; rw [he,List.reverse_reverse,ofBits,Nat.foldr_bit_bits,hf]

end
end FuzzyExtractors.ImprovedJSFull.Uniform
namespace FuzzyBits
open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS
open Turing.MultiTapeTM
open ComputableTidilyInPolyTime

abbrev D := ℕ × ℕ × ℕ × Bits
abbrev encD := encPair encNat (encPair encUnary (encPair encUnary encBits))
abbrev B := List Bits
abbrev encB := encList encBits
variable {γ : Type} {E : γ ↪ List Bool}


def chunk (w : ℕ) (x : Bits) (i : ℕ) := (x.drop (i*w)).take w

def digit (w : ℕ) (x : Bits) (i : ℕ) := ofBits (chunk w x i)

def write (k w : ℕ) (f : ℕ → ℕ) := (List.range k).flatMap fun i => fixedBits w (f i)

def mulStep (d : D) (y r : Bits) (b : ℕ) : Bits :=
  let p := d.1
  let k := d.2.1
  let w := d.2.2.1
  let a := d.2.2.2
  write k w fun i =>
    ((if i = 0 then 0 else digit w r (i-1)) + b * digit w y i +
      (p - digit w r (k-1)) * digit w a i) % p

def mul (d : D) (x y : Bits) : Bits :=
  ((List.range d.2.1).map (digit d.2.2.1 x)).reverse.foldl
    (mulStep d y) (write d.2.1 d.2.2.1 (fun _ => 0))

def sub (d : D) (x y : Bits) : Bits :=
  write d.2.1 d.2.2.1 fun i =>
    (digit d.2.2.1 x i + (d.1 - digit d.2.2.1 y i)) % d.1

lemma fixed_eq (w x : ℕ) : fixedBits w x = (List.range w).map x.testBit := by
  apply List.ext_getElem <;> simp [fixedBits]

@[fun_prop] lemma pt_fixed {w x : γ → ℕ}
    (hw : ComputableTidilyInPolyTime w E encUnary) (hx : ComputableTidilyInPolyTime x E encNat) :
    ComputableTidilyInPolyTime (fun a => fixedBits (w a) (x a)) E encBits := by
  simp only [fixed_eq]
  apply listToBits.comp
  apply mapWithInput (encA := encUnary) (f := fun a i => (x a).testBit i) (list := fun a => List.range (w a))
  · exact ComputableTidilyInPolyTime.range.comp hw
  · exact binary_testBit (hx.comp (fst _ _)) (snd _ _)

@[fun_prop] lemma pt_digit {w i : γ → ℕ} {x : γ → Bits}
    (hw : ComputableTidilyInPolyTime w E encUnary) (hx : ComputableTidilyInPolyTime x E encBits)
    (hi : ComputableTidilyInPolyTime i E encUnary) :
    ComputableTidilyInPolyTime (fun a => digit (w a) (x a) (i a)) E encNat := by
  unfold digit chunk
  exact bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hx (show
    ComputableTidilyInPolyTime (fun a => i a * w a) E encUnary by fun_prop)) hw)

@[fun_prop] lemma pt_write {k w : γ → ℕ} {f : γ → ℕ → ℕ}
    (hk : ComputableTidilyInPolyTime k E encUnary)
    (hw : ComputableTidilyInPolyTime w E encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair E encUnary) encNat) :
    ComputableTidilyInPolyTime (fun a => write (k a) (w a) (f a)) E encBits := by
  apply flatMapToBitsWithInput (enc := encUnary)
    (f := fun a i => fixedBits (w a) (f a i)) (list := fun a => List.range (k a))
  · exact ComputableTidilyInPolyTime.range.comp hk
  · exact pt_fixed (hw.comp (fst _ _)) hf

lemma pt_mulStep :
    ComputableTidilyInPolyTime (fun a : ((D × Bits) × Bits) × ℕ =>
      mulStep a.1.1.1 a.1.1.2 a.1.2 a.2)
      (encPair (encPair (encPair encD encBits) encBits) encNat) encBits := by
  unfold mulStep
  fun_prop

lemma pt_sub :
    ComputableTidilyInPolyTime (fun a : (D × Bits) × Bits =>
      sub a.1.1 a.1.2 a.2) (encPair (encPair encD encBits) encBits) encBits := by
  unfold sub
  fun_prop

lemma write_len (k w : ℕ) (f : ℕ → ℕ) : (write k w f).length = k*w := by
  induction k with
  | zero => simp [write]
  | succ k ih =>
    unfold write at *
    simp [List.range_succ, Nat.succ_mul,fixedBits] at *

lemma mul_fold_len (d : D) (y : Bits) (l : List ℕ) :
    (l.foldl (mulStep d y) (write d.2.1 d.2.2.1 (fun _ => 0))).length = d.2.1*d.2.2.1 := by
  induction l using List.reverseRecOn with
  | nil => exact write_len _ _ _
  | append_singleton l i _ => simp [List.foldl_append,mulStep,write_len]

lemma pt_mul :
    ComputableTidilyInPolyTime (fun a : (D × Bits) × Bits =>
      mul a.1.1 a.1.2 a.2) (encPair (encPair encD encBits) encBits) encBits := by
  unfold mul
  apply foldlWith (γ := (D × Bits) × Bits) (encA := encNat) (encP := encPair encD encBits) (encL := encList encNat)
    (step := fun p r b => mulStep p.1 p.2 r b)
    (par := fun a => (a.1.1,a.2)) (B := fun a => a.1.1.2.1 * a.1.1.2.2.1)
  · fun_prop
  · fun_prop
  · fun_prop
  · exact pt_mulStep
  · apply ComputableTidilyInPolyTime.polyBounded; fun_prop
  · intro a i _
    exact (mul_fold_len _ _ _).le

@[fun_prop] lemma pt_mul' {d : γ → D} {x y : γ → Bits}
    (hd : ComputableTidilyInPolyTime d E encD)
    (hx : ComputableTidilyInPolyTime x E encBits)
    (hy : ComputableTidilyInPolyTime y E encBits) :
    ComputableTidilyInPolyTime (fun a => mul (d a) (x a) (y a)) E encBits :=
  pt_mul.comp ((hd.prod hx).prod hy)

@[fun_prop] lemma pt_sub' {d : γ → D} {x y : γ → Bits}
    (hd : ComputableTidilyInPolyTime d E encD)
    (hx : ComputableTidilyInPolyTime x E encBits)
    (hy : ComputableTidilyInPolyTime y E encBits) :
    ComputableTidilyInPolyTime (fun a => sub (d a) (x a) (y a)) E encBits :=
  pt_sub.comp ((hd.prod hx).prod hy)

def one (d : D) := write d.2.1 d.2.2.1 fun j => if j = 0 then 1 else 0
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

variable {F : Type} [Field F] [Fintype F] (P : Presentation F)

def spec : D :=
  (P.p,P.k,P.digitWidth,
    (List.ofFn P.coefficients).flatMap fun j => fixedBits P.digitWidth j.val)

lemma digit_decode {n : ℕ} (f : Fin n → Fin P.p) (i : ℕ) (hi : i < n) :
    digit P.digitWidth ((List.ofFn f).flatMap fun j => fixedBits P.digitWidth j.val) i =
      (f ⟨i,hi⟩).val := by
  rw [digit,chunk_flat _ _ _ (by simp [fixedBits]) _ (by simpa using hi),List.getElem_ofFn]
  exact decode _ _ ((f ⟨i,hi⟩).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))

lemma digit_elem (x : F) (i : ℕ) (hi : i < P.k) :
    digit P.digitWidth (P.encodeElement x) i = (P.coordinates x ⟨i,hi⟩).val :=
  digit_decode P _ i hi

lemma modP (x : ℕ) : ((x % P.p : ℕ) : F) = x := by
  let : Fact P.p.Prime := ⟨P.prime⟩
  have h := ZMod.natCast_zmod_val (x : ZMod P.p)
  rw [ZMod.val_natCast] at h
  simpa only [map_natCast] using congrArg P.scalar h

lemma charP : (P.p : F) = 0 := by
  simpa using (modP P P.p).symm

lemma write_ok (f : ℕ → ℕ) (x : F)
    (hb : ∀ i < P.k, f i < P.p)
    (hx : ∑ i : Fin P.k, (f i.val : F) * P.generator^i.val = x) :
    write P.k P.digitWidth f = P.encodeElement x := by
  let a : Fin P.k → Fin P.p := fun i => ⟨f i.val,hb _ i.isLt⟩
  have ha := P.reconstruct (P.coordinates.symm a)
  rw [Equiv.apply_symm_apply] at ha
  simp only [map_natCast] at ha
  have he : P.coordinates.symm a = x := ha.trans hx
  rw [← he,Presentation.encodeElement,Equiv.apply_symm_apply]
  unfold write
  rw [List.ofFn_eq_map,List.flatMap_map]
  change _ = (List.finRange P.k).flatMap
    ((fun i : ℕ => fixedBits P.digitWidth (f i)) ∘ Fin.val)
  have h : (List.finRange P.k).map Fin.val = List.range P.k := by
    apply List.ext_getElem <;> simp
  rw [← h,List.flatMap_map]; rfl

lemma eval_coords (x : F) :
    (∑ i : Fin P.k, (digit P.digitWidth (P.encodeElement x) i.val : F) *
      P.generator ^ i.val) = x := by
  simpa only [digit_elem P x _ (Fin.isLt _), map_natCast] using (P.reconstruct x).symm

lemma sub_ok (x y : F) : sub (spec P) (P.encodeElement x) (P.encodeElement y) =
    P.encodeElement (x-y) := by
  unfold sub spec
  apply write_ok
  · intro i _
    exact Nat.mod_lt _ P.prime.pos
  · conv_rhs => rw [← eval_coords P x, ← eval_coords P y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [modP, Nat.cast_add,Nat.cast_sub (show digit P.digitWidth (P.encodeElement y) i.val ≤ P.p by
      rw [digit_elem P y _ i.isLt]; exact (P.coordinates y i).isLt.le),charP]
    ring

lemma eval_modulus :
    (∑ i : Fin P.k, (digit P.digitWidth (spec P).2.2.2 i.val : F) *
      P.generator ^ i.val) + P.generator ^ P.k = 0 := by
  have htop := P.monic.coeff_natDegree
  rw [P.degree,modulusPolynomial,Polynomial.finsetSum_coeff,Fin.sum_univ_castSucc] at htop
  have hz : ∀ i : Fin P.k, P.k ≠ i.val := fun i => i.isLt.ne'
  simp [hz] at htop
  have h := P.root
  rw [modulusPolynomial,Polynomial.eval₂_finsetSum, Fin.sum_univ_castSucc] at h
  simp only [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Fin.val_last,Fin.val_castSucc,htop,map_one,one_mul] at h
  simp only [map_natCast] at h
  convert h using 2
  apply Finset.sum_congr rfl
  intro i _
  unfold spec
  dsimp only
  rw [digit_decode P _ i.val (by omega)]
  rfl

omit [Fintype F] in
lemma eval_shift {k : ℕ} (hk : 0 < k) (f : ℕ → F) (g : F) :
    (∑ i : Fin k, (if i.val = 0 then 0 else f (i.val - 1)) * g^i.val)
    + f (k-1) * g^k = g * ∑ i : Fin k, f i.val * g^i.val := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i : Fin (k+1) => f i.val * g^i.val)]
    simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,if_true,zero_mul,
      Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,zero_add,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring

lemma zero_ok :
    write P.k P.digitWidth (fun _ => 0) = P.encodeElement 0 :=
  write_ok P _ _ (fun _ _ => P.prime.pos) (by simp)

lemma one_ok : one (spec P) = P.encodeElement 1 := by
  unfold one spec
  apply write_ok
  · intro i _
    split
    · exact P.prime.one_lt
    · exact P.prime.pos
  · let j : Fin P.k := ⟨0,P.positiveDegree⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hi
      have hh : i.val ≠ 0 := fun he => hi (Fin.ext he)
      simp [hh]
    · simp

lemma mulStep_ok (x y : F) (b : ℕ) :
    mulStep (spec P) (P.encodeElement y) (P.encodeElement x) b =
      P.encodeElement (P.generator * x + b * y) := by
  unfold mulStep
  dsimp only [spec]
  apply write_ok
  · intro i _
    exact Nat.mod_lt _ P.prime.pos
  let f (i : ℕ) : F := digit P.digitWidth (P.encodeElement x) i
  have hs := eval_shift P.positiveDegree f P.generator
  rw [show (∑ i : Fin P.k, f i.val * P.generator^i.val) = x from eval_coords P x] at hs
  have htop : digit P.digitWidth (P.encodeElement x) (P.k-1) ≤ P.p := by
    rw [digit_elem P x _ (by have := P.positiveDegree; omega)]
    exact Fin.isLt _ |>.le
  simp only [modP,Nat.cast_add,Nat.cast_mul,Nat.cast_sub htop,charP,zero_sub,Nat.cast_ite,
    Nat.cast_zero,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [eval_coords P y]
  have hm := eval_modulus P
  dsimp only [spec] at hm
  rw [eq_neg_of_add_eq_zero_left hm]
  unfold f at hs
  linear_combination hs

lemma horner_ok (n : ℕ) (f : ℕ → ℕ) (y : F) :
    ((List.range n).map f).reverse.foldl (mulStep (spec P) (P.encodeElement y))
      (P.encodeElement 0) =
    P.encodeElement ((∑ i : Fin n, (f i.val : F) * P.generator^i.val) * y) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map,List.reverse_cons,List.foldl_append,
      ih,List.foldl_cons,List.foldl_nil,mulStep_ok,Fin.sum_univ_succ]
    simp only [Function.comp_apply,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
      ← mul_assoc,← Finset.sum_mul]
    congr 1
    ring

lemma mul_ok (x y : F) : mul (spec P) (P.encodeElement x) (P.encodeElement y) =
    P.encodeElement (x*y) := by
  unfold mul
  rw [show write (spec P).2.1 (spec P).2.2.1 (fun _ => 0) = P.encodeElement 0 from zero_ok P,
    horner_ok]
  change P.encodeElement ((∑ i : Fin P.k, (digit P.digitWidth (P.encodeElement x) i.val : F) *
    P.generator ^ i.val) * y) = _
  rw [eval_coords]

end FuzzyBits

namespace FuzzyExtractors.ImprovedJSFull.Uniform
open Turing.MultiTapeTM Polynomial ComputableTidilyInPolyTime
set_option maxHeartbeats 1000000

variable {A B : Format}

lemma Ezero (A : Format) : Eff A elt (fun _ _ => 0) := by
  have h : ComputableTidilyInPolyTime
      (fun d : D => FuzzyBits.write d.2.1 d.2.2.1 (fun _ => 0)) encD encBits := by fun_prop
  exact ⟨_,h.comp (fst _ _),fun w a => FuzzyBits.zero_ok w.P⟩

lemma Eone (A : Format) : Eff A elt (fun _ _ => 1) := by
  have h : ComputableTidilyInPolyTime FuzzyBits.one encD encBits := by
    unfold FuzzyBits.one
    fun_prop
  exact ⟨_,h.comp (fst _ _),fun w a => FuzzyBits.one_ok w.P⟩

lemma Emul : Eff (elt ⊗ₑ elt) elt (fun _ z => z.1 * z.2) := by
  have h := snd encD (encPair encBits encBits)
  exact ⟨_,FuzzyBits.pt_mul' (fst _ _) h.fst' h.snd',fun w z => FuzzyBits.mul_ok w.P _ _⟩

lemma Esub : Eff (elt ⊗ₑ elt) elt (fun _ z => z.1 - z.2) := by
  have h := snd encD (encPair encBits encBits)
  exact ⟨_,FuzzyBits.pt_sub' (fst _ _) h.fst' h.snd',fun w z => FuzzyBits.sub_ok w.P _ _⟩

lemma Eeq : Eff (elt ⊗ₑ elt) bit (fun _ z => decide (z.1 = z.2)) := by
  refine ⟨_,(decide_eq encBits).comp (snd encD _),fun w z => ?_⟩
  have hh : Function.Injective w.P.encodeElement := by
    intro x y h
    apply w.P.coordinates.injective
    ext i
    rw [← FuzzyBits.digit_elem w.P x _ i.isLt,h,FuzzyBits.digit_elem w.P y _ i.isLt]
  change decide (w.P.encodeElement z.1 = w.P.encodeElement z.2) = decide (z.1 = z.2)
  simp [hh.eq_iff]

lemma Einv : Eff elt elt (fun _ z => z⁻¹) := by
  let st (w : W) (x s : w.F) (b : Bool) := if b then s*s*x else s*s
  have hst : Eff ((elt ⊗ₑ elt) ⊗ₑ bit) elt (fun w z => st w z.1.1 z.1.2 z.2) := by
    have hz := Efst (elt ⊗ₑ elt) bit
    have hs := Emul.comp (hz.snd.pair hz.snd)
    exact (Esnd _ _).cond (Emul.comp (hs.pair hz.fst)) hs
  have hp : Eff elt elt (fun w x => x^(Fintype.card w.F - 2)) := by
    apply Eff.powAny (res := fun _ x i => x^i) (step := st)
      ((Ecard elt).app2 (Econst _ encNat 2) binary_sub) (Eone elt) hst (Ewidth _)
    · intros; simp
    · intro w a i c; cases c <;> simp [st,Nat.bit,pow_succ,pow_mul,mul_pow]
    · intro w a j; exact (size_elt _ _).le
    · intros; rfl
  refine ((Eeq.comp ((EId elt).pair (Ezero elt))).cond (Ezero elt) hp).congr ?_
  intro w x
  by_cases hx : x = 0
  · simp [hx]
  · simp only [decide_eq_true_eq,if_neg hx]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,show Fintype.card w.F - 2 + 1 = Fintype.card w.F - 1 from by
      have : 1 < Fintype.card w.F := Fintype.one_lt_card
      omega]
    exact FiniteField.pow_card_sub_one_eq_one x hx

lemma Eff.list {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A (lst elt) (fun w a => (p w a).coeffList) := hp

lemma Eff.degree {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A uN (fun w a => deg (p w a)) :=
  hp.list.len.congr (fun _ _ => length_coeffList_eq_withBotSucc_degree _)

lemma d_eq {F : Type} [Field F] {p : Polynomial F} (hp : p ≠ 0) : deg p = p.natDegree + 1 := by
  rw [deg,withBotSucc_degree_eq_natDegree_add_one hp]

@[simp] lemma d_zero {F : Type} [Field F] : deg (0 : Polynomial F) = 0 := by simp [deg]

lemma d_le {F : Type} [Field F] (p : Polynomial F) (n : ℕ) :
    deg p ≤ n ↔ p.degree < (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [d_eq hp,degree_eq_natDegree hp]
  norm_cast

lemma d_nd {F : Type} [Field F] (p : Polynomial F) : p.natDegree ≤ deg p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [d_eq hp];omega

lemma Eff.coeff {p : ∀ w, A.val w → Polynomial w.F}
    {i : ∀ w, A.val w → ℕ} (hp : Eff A poly p) (hi : Eff A uN i) :
    Eff A elt (fun w a => (p w a).coeff (i w a)) := by
  refine (hp.list.rev.get hi (Ezero A)).congr ?_
  intro w a
  rw [coeffList,← List.map_reverse,List.reverse_reverse,List.getD_eq_getElem?_getD]
  by_cases h : i w a < deg (p w a)
  · rw [List.getElem?_eq_getElem (by simpa [deg] using h)]
    simp
  · rw [List.getElem?_eq_none (by simpa [deg] using le_of_not_gt h)]
    exact (coeff_eq_zero_of_degree_lt ((d_le _ _).mp (le_of_not_gt h))).symm

def scan {F : Type} [Field F] [DecidableEq F] (p : Polynomial F) (acc i : ℕ) :=
  if p.coeff i = 0 then acc else i+1

lemma scan_spec {F : Type} [Field F] [DecidableEq F] (p : Polynomial F) (n : ℕ) (h : deg p ≤ n) :
    (List.range n).foldl (scan p) 0 = deg p := by
  induction n with
  | zero => simp only [List.range_zero,List.foldl_nil];omega
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,scan]
    split
    next he =>
      apply ih
      by_contra hlt
      have hp : p ≠ 0 := by intro hz; simp [hz] at hlt
      have hl := d_eq hp
      rw [show n = p.natDegree by omega,coeff_natDegree] at he
      exact leadingCoeff_ne_zero.mpr hp he
    next he =>
      have hl := le_degree_of_ne_zero he
      exact le_antisymm (by by_contra! hh; exact (not_lt.mpr hl) ((d_le _ _).mp (by omega))) h

lemma Ebuild {p : ∀ w, A.val w → Polynomial w.F}
    {n : ∀ w, A.val w → ℕ} (hn : Eff A uN n)
    (h : ∀ w a, deg (p w a) ≤ n w a)
    (hc : Eff (A ⊗ₑ uN) elt (fun w z => (p w z.1).coeff z.2)) :
    Eff A poly p := by
  have hs : Eff ((A ⊗ₑ uN) ⊗ₑ uN) uN (fun w z => scan (p w z.1.1) z.1.2 z.2) := by
    have hf := Efst (A ⊗ₑ uN) uN
    have hi := Esnd (A ⊗ₑ uN) uN
    have he := Eeq.comp ((hc.comp (hf.fst.pair hi)).pair (Ezero _))
    refine (he.cond hf.snd (hi.app2 (Econst _ encUnary 1) unary_add)).congr ?_
    intros; simp [scan]
  have hd : Eff A uN (fun w a => deg (p w a)) := by
    refine (hn.range.fold (f := fun w a => scan (p w a)) (Econst _ encUnary 0) hs hn ?_).congr
      (fun w a => scan_spec _ _ (h w a))
    intro w a xs hxs
    rw [size]
    change (encUnary _).length ≤ _
    rw [encUnary_apply,List.length_replicate]
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs y ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,scan]
      split
      · exact ih ((List.prefix_append _ _).trans hxs)
      · exact List.mem_range.mp (hxs.subset (by simp))
  obtain ⟨g,hg,eg⟩ := hd.range.rev.map (C := elt) (f := fun w a i => (p w a).coeff i) hc
  exact ⟨g,hg,eg⟩

lemma Emono : Eff (uN ⊗ₑ elt) poly (fun _ z => C z.2 * X ^ z.1) := by
  apply Ebuild ((Efst uN elt).app2 (Econst _ encUnary 1) unary_add)
  · intro w z
    exact (d_le _ _).mpr ((degree_C_mul_X_pow_le _ _).trans_lt (by norm_cast;omega))
  · have hf := Efst (uN ⊗ₑ elt) uN
    have he := (Esnd _ _).app2 hf.fst (decide_eq encUnary)
    refine (he.cond hf.snd (Ezero _)).congr ?_
    intros; simp

lemma EsubP : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 - z.2) := by
  have hl := Efst poly poly
  have hr := Esnd poly poly
  apply Ebuild (hl.degree.app2 hr.degree unary_add)
  · intro w z
    apply (d_le _ _).mpr
    apply (degree_sub_le _ _).trans_lt
    exact max_lt ((d_le _ _).mp (Nat.le_add_right _ _)) ((d_le _ _).mp (Nat.le_add_left _ _))
  · have hf := Efst (poly ⊗ₑ poly) uN
    have hi := Esnd (poly ⊗ₑ poly) uN
    refine (Esub.comp ((hf.fst.coeff hi).pair (hf.snd.coeff hi))).congr ?_
    intros; simp

lemma Eadd : Eff (elt ⊗ₑ elt) elt (fun _ z => z.1 + z.2) := by
  refine (Esub.comp ((Efst elt elt).pair (Esub.comp ((Ezero _).pair (Esnd elt elt))))).congr ?_
  intros; simp

lemma Esum {n : ∀ w, A.val w → ℕ} {f : ∀ w, A.val w → ℕ → w.F}
    (hn : Eff A uN n) (hf : Eff (A ⊗ₑ uN) elt (fun w z => f w z.1 z.2)) :
    Eff A elt (fun w a => ∑ i ∈ Finset.range (n w a), f w a i) := by
  have hz := Efst (A ⊗ₑ elt) uN
  have hs := Eadd.comp (hz.snd.pair (hf.comp (hz.fst.pair (Esnd _ _))))
  refine (hn.range.fold (f := fun w a s i => s + f w a i) (Ezero _) hs (Ewidth _)
    (fun w _ _ _ => (size_elt w _).le)).congr ?_
  intro w a
  generalize n w a = m
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]

lemma EmulP : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 * z.2) := by
  have hl := Efst poly poly
  have hr := Esnd poly poly
  apply Ebuild ((hl.degree.app2 hr.degree unary_add).app2 (Econst _ encUnary 1) unary_add)
  · intro w z
    have hh := natDegree_mul_le (p := z.1) (q := z.2)
    have hd : ∀ p : Polynomial w.F, deg p ≤ p.natDegree + 1 := by
      intro p
      by_cases hp : p = 0
      · simp [hp]
      exact (d_eq hp).le
    exact (hd _).trans (Nat.succ_le_succ (hh.trans (Nat.add_le_add (d_nd _) (d_nd _))))
  · have hi := Esnd (poly ⊗ₑ poly) uN
    have hn := hi.app2 (Econst _ encUnary 1) unary_add
    have hz := Efst ((poly ⊗ₑ poly) ⊗ₑ uN) uN
    have hj := Esnd ((poly ⊗ₑ poly) ⊗ₑ uN) uN
    have hs := Emul.comp ((hz.fst.fst.coeff hj).pair (hz.fst.snd.coeff (hz.snd.app2 hj unary_sub)))
    refine (Esum (A := (poly ⊗ₑ poly) ⊗ₑ uN) (f := fun _ z i => z.1.1.coeff i * z.1.2.coeff (z.2-i)) hn hs).congr ?_
    intro w z
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; rfl


noncomputable section

variable {K : Type} [Field K]

lemma deg_lt {p q : K[X]} : deg p < deg q ↔ degree p < degree q := by
  by_cases h : q = 0
  · simp [h]
  rw [d_eq h,Nat.lt_succ_iff,d_le,degree_eq_natDegree h]

lemma deg_le {p q : K[X]} : deg p ≤ deg q ↔ degree p ≤ degree q := by
  rw [← not_lt,← not_lt (a := q.degree),deg_lt]

lemma deg_eq_zero {p : K[X]} : deg p = 0 ↔ p = 0 := by
  by_cases h : p = 0
  · simp [h]
  simp [d_eq h,h]

lemma nd_eq (p : K[X]) : p.natDegree = deg p - 1 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [d_eq hp];omega

def dq (r q : K[X]) :=
  C (r.leadingCoeff * q.leadingCoeff⁻¹) * X ^ (r.natDegree - q.natDegree)

def step (q : K[X]) (z : K[X] × K[X]) :=
  if deg q = 0 then z else if deg z.2 < deg q then z
  else (z.1 + dq z.2 q, z.2 - q * dq z.2 q)

lemma drop {q r : K[X]} (hq : q ≠ 0) (hl : deg q ≤ deg r) :
    deg (r - q * dq r q) < deg r ∧ deg (dq r q) ≤ deg r := by
  have hr : r ≠ 0 := by
    intro h
    rw [h,d_zero] at hl
    exact hq (deg_eq_zero.mp (by omega))
  have hd := degree_C_mul_X_pow (r.natDegree - q.natDegree)
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hr) (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)))
  have hn := d_eq hq
  have hm := d_eq hr
  constructor
  · apply deg_lt.mpr
    apply degree_sub_lt_left _ hr
    · rw [leadingCoeff_mul,dq,leadingCoeff_C_mul_X_pow]
      field_simp [leadingCoeff_ne_zero.mpr hq]
    · rw [degree_mul,dq,hd,degree_eq_natDegree hr,degree_eq_natDegree hq]
      norm_cast; omega
  · rw [deg_le,dq,hd,degree_eq_natDegree hr]
    norm_cast;omega

def iterateDiv (p q : K[X]) (j : ℕ) := (step q)^[j] (0,p)

lemma iterate_inv (p q : K[X]) (j : ℕ) :
    let z := iterateDiv p q j
    p = q * z.1 + z.2 ∧ deg z.1 ≤ deg p ∧ deg z.2 ≤ deg p ∧
      (q = 0 ∧ z.1 = 0 ∨ deg z.2 < deg q ∨ deg z.2 + j ≤ deg p) := by
  induction j with
  | zero => simp [iterateDiv]
  | succ j ih =>
    let z := iterateDiv p q j
    change p = q * z.1 + z.2 ∧ deg z.1 ≤ deg p ∧ deg z.2 ≤ deg p ∧
      (q = 0 ∧ z.1 = 0 ∨ deg z.2 < deg q ∨ deg z.2 + j ≤ deg p) at ih
    obtain ⟨he,ha,hb,hc⟩ := ih
    have hh : iterateDiv p q (j+1) = step q z := Function.iterate_succ_apply' _ _ _
    rw [hh,step]
    split
    next hq =>
      have hzero := deg_eq_zero.mp hq
      have hs : z.1 = 0 := by
        simp [z,iterateDiv,show step q = id by funext x; simp [step,hq]]
      exact ⟨he,ha,hb,.inl ⟨hzero,hs⟩⟩
    split
    next h => exact ⟨he,ha,hb,.inr (.inl h)⟩
    next hq h =>
      have hd := drop (mt deg_eq_zero.mpr hq) (le_of_not_gt h)
      refine ⟨?_,?_,hd.1.le.trans hb,.inr (.inr ?_)⟩
      · dsimp;rw [he];ring
      · apply deg_le.mpr
        exact (degree_add_le _ _).trans (max_le (deg_le.mp ha) (deg_le.mp (hd.2.trans hb)))
      · dsimp
        simp only [mt deg_eq_zero.mpr hq,false_and,false_or,h] at hc
        omega

lemma iterate_spec (p q : K[X]) : iterateDiv p q (deg p) = (p / q,p % q) := by
  obtain ⟨he,_,_,hc⟩ := iterate_inv p q (deg p)
  let z := iterateDiv p q (deg p)
  change p = q*z.1 + z.2 at he
  change z = _
  by_cases hq : q = 0
  · have hs : z.1 = 0 := by
      simp [z,iterateDiv,show step q = id by funext x; simp [step,hq]]
    rw [hq,zero_mul,zero_add] at he
    exact Prod.ext (by simp [hq,hs]) (by simp [hq,← he])
  have hl : deg z.2 < deg q := by
    have hn := mt deg_eq_zero.mp hq
    change q = 0 ∧ z.1 = 0 ∨ deg z.2 < deg q ∨ deg z.2 + deg p ≤ deg p at hc
    simp only [hq,false_and,false_or] at hc
    omega
  have hr : p % q = z.2 := by
    rw [← (mod_eq_self_iff hq).mpr (deg_lt.mp hl)]
    exact mod_eq_of_dvd_sub ⟨z.1,by rw [he];ring⟩
  apply Prod.ext _ hr.symm
  apply mul_left_cancel₀ hq
  have hd := EuclideanDomain.div_add_mod p q
  rw [hr] at hd
  exact add_right_cancel (he.symm.trans hd.symm)

lemma Eff.natDeg {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A uN (fun w z => (p w z).natDegree) :=
  (hp.degree.app2 (Econst _ encUnary 1) unary_sub).congr (fun _ _ => (nd_eq _).symm)

lemma Eff.lead {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A elt (fun w z => (p w z).leadingCoeff) := hp.coeff hp.natDeg

lemma EzP (A : Format) : Eff A poly (fun _ _ => 0) := by
  refine (Emono.comp ((Econst A encUnary 0).pair (Ezero _))).congr ?_
  intros;simp

lemma Eplus : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 + z.2) := by
  refine (EsubP.comp ((Efst poly poly).pair (EsubP.comp ((EzP _).pair (Esnd poly poly))))).congr ?_
  intros;simp

lemma Estep : Eff ((poly ⊗ₑ poly) ⊗ₑ (poly ⊗ₑ poly)) (poly ⊗ₑ poly)
    (fun _ z => step z.1.2 z.2) := by
  have hq := (Efst (poly ⊗ₑ poly) (poly ⊗ₑ poly)).snd
  have hz := Esnd (poly ⊗ₑ poly) (poly ⊗ₑ poly)
  have hr := hz.snd
  have ht := Emul.comp (hr.lead.pair (Einv.comp hq.lead))
  have hm := Emono.comp ((hr.natDeg.app2 hq.natDeg unary_sub).pair ht)
  have hrem := EsubP.comp (hr.pair (EmulP.comp (hq.pair hm)))
  have hquo := Eplus.comp (hz.fst.pair hm)
  have he := hq.degree.app2 (Econst _ encUnary 0) (decide_eq encUnary)
  have hl := hr.degree.app2 hq.degree unary_lt
  refine (he.cond hz (hl.cond hz (hquo.pair hrem))).congr ?_
  intros; simp only [step,dq,decide_eq_true_eq]

lemma size_pair (A B : Format) (w : W) (x : A.val w) (y : B.val w) :
    size (A ⊗ₑ B) w (x,y) = 2*size A w x+1+size B w y := by
  exact length_encPair (enc₁ := A.enc) (enc₂ := B.enc) (A.code w x,B.code w y)

lemma size_poly (w : W) (p : w.F[X]) : size poly w p ≤ deg p * (2*width w+1) := by
  rw [← show p.coeffList.length = deg p from length_coeffList_eq_withBotSucc_degree p,
    ← List.length_map (f := w.P.encodeElement)]
  refine length_encList_le encBits _ ?_
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact (size_elt w a).le

lemma Edivmod : Eff (poly ⊗ₑ poly) (poly ⊗ₑ poly) (fun _ z => (z.1 / z.2,z.1 % z.2)) := by
  have hf := Efst poly poly
  have co (k : ℕ) := Econst (poly ⊗ₑ poly) encUnary k
  have hk := ((co 2).app2 (Ewidth _) unary_mul).app2 (co 1) unary_add
  have hl := hf.degree.app2 hk unary_mul
  have hm := (((co 2).app2 hl unary_mul).app2 (co 1) unary_add).app2 hl unary_add
  refine (hf.degree.iter (A := poly ⊗ₑ poly) (C := poly ⊗ₑ poly) (f := fun _ z => step z.2) ((EzP _).pair hf) Estep hm ?_).congr
    (fun _ _ => iterate_spec _ _)
  intro w a j _
  let z := iterateDiv a.1 a.2 j
  have hh := iterate_inv a.1 a.2 j
  have ha := (size_poly w z.1).trans (Nat.mul_le_mul_right _ hh.2.1)
  have hb := (size_poly w z.2).trans (Nat.mul_le_mul_right _ hh.2.2.1)
  exact (size_pair poly poly w z.1 z.2).le.trans
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1) hb)

end
end FuzzyExtractors.ImprovedJSFull.Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform

theorem solution : Arithmetic := by
  exact ⟨Ezero _,Eone _,Esub,Emul,Eeq,Einv,Emono,EsubP,EmulP,Edivmod.fst,Edivmod.snd⟩
