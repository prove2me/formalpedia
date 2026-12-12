-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.uniform_split
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T04:54:16.573642+00:00
-- url     : https://prove2.me/submissions/b7d747cd-1270-43b8-937a-ed9021d0ff14

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
import Theorems.hex_65.hex_42.Thm_FuzzyExtractors_ImprovedJSFull_uniform_arithmetic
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
open Turing.MultiTapeTM Polynomial ComputableTidilyInPolyTime
set_option maxHeartbeats 1000000

variable {A B : Format}

local instance : Arithmetic := uniform_arithmetic
lemma Ezero (A : Format) : Eff A elt (fun _ _ => 0) := Arithmetic.zero.comp (Econst _ encBool false)
lemma Eone (A : Format) : Eff A elt (fun _ _ => 1) := Arithmetic.one.comp (Econst _ encBool false)
abbrev Emul := Arithmetic.mul
abbrev Esub := Arithmetic.sub
abbrev Eeq := Arithmetic.eq
abbrev Einv := Arithmetic.inv
abbrev Emono := Arithmetic.mono
abbrev EsubP := Arithmetic.subP
abbrev EmulP := Arithmetic.mulP
abbrev EdivP := Arithmetic.divP
abbrev EmodP := Arithmetic.modP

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


lemma EconstP : Eff elt poly (fun _ x => C x) := by
  refine (Emono.comp ((Econst elt encUnary 0).pair (EId _))).congr ?_
  intros; simp

lemma EXp : Eff uN poly (fun _ n => X^n) := by
  refine (Emono.comp ((EId uN).pair (Eone _))).congr ?_
  intros; simp

lemma EpolyBound {n : ∀ w, A.val w → ℕ} (hn : Eff A uN n) :
    Eff A uN (fun w a => n w a * (2*width w+1)) :=
  hn.app2 (((Econst _ encUnary 2).app2 (Ewidth _) unary_mul).app2 (Econst _ encUnary 1)
    unary_add) unary_mul

def both (k : ℕ) := 2*k+1+k

lemma Eboth {f : ∀ w, A.val w → ℕ} (hf : Eff A uN f) :
    Eff A uN (fun w a => both (f w a)) :=
  (((Econst _ encUnary 2).app2 hf unary_mul).app2 (Econst _ encUnary 1) unary_add).app2 hf unary_add

lemma szBoth {w : W} {x : A.val w} {y : B.val w} {k : ℕ}
    (hx : size A w x ≤ k) (hy : size B w y ≤ k) :
    size (A ⊗ₑ B) w (x,y) ≤ both k := by rw [size_pair,both];omega

lemma Eff.filter {l : ∀ w, A.val w → List (B.val w)} {f : ∀ w, A.val w → B.val w → Bool}
    (hl : Eff A (lst B) l) (hf : Eff (A ⊗ₑ B) bit (fun w z => f w z.1 z.2)) :
    Eff A (lst B) (fun w a => (l w a).filter (f w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨f',hf',ef⟩ := hf
  let X := encPair encD A.enc
  have hx := ComputableTidilyInPolyTime.fst X B.enc
  have hu := (ComputableTidilyInPolyTime.fst encD A.enc).comp hx
  have hv := (ComputableTidilyInPolyTime.snd encD A.enc).comp hx
  have hy := ComputableTidilyInPolyTime.snd X B.enc
  refine ⟨_,filterWithInput (encA := B.enc) (encIn := X)
    (test := fun q b => f' (q.1,q.2,b)) hl' (hf'.comp (hu.prod (hv.prod hy))),
    fun w a => ?_⟩
  rw [el]
  change ((l w a).map _).filter _ = ((l w a).filter _).map _
  generalize l w a = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : f' (descr w,A.code w a,B.code w x) = f w a x := ef w (a,x)
    simp only [List.map_cons,List.filter_cons,hh]
    split <;> simp [ih]



def mpow (p x : K[X]) (n : ℕ) := if deg p = 0 then 0 else (x^n)%p

lemma mpow_eval {p : K[X]} (hp : p ≠ 0) (x : K[X]) (n : ℕ) (a : K) (ha : p.eval a = 0) :
    (mpow p x n).eval a = x.eval a ^ n := by
  simp [mpow,deg_eq_zero,hp,EuclideanDomain.mod_eq_sub_mul_div,ha]

lemma mpow_step (p x : K[X]) (i : ℕ) (b : Bool) :
    let y := mpow p x i
    (if b then (y*y*x)%p else (y*y)%p) = mpow p x (Nat.bit b i) := by
  by_cases h : deg p = 0
  · simp [mpow,h]
  simp only [mpow,if_neg h]
  have he : p ∣ (x ^ i % p)*(x ^ i % p) - x^i*x^i := by
    refine ⟨-(x^i/p)*((x^i%p)+x^i),?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div];ring
  cases b
  · simp only [Bool.false_eq_true,if_false,Nat.bit]
    apply mod_eq_of_dvd_sub
    simpa [pow_mul,pow_two,mul_pow] using he
  · simp only [if_true,Nat.bit]
    apply mod_eq_of_dvd_sub
    simpa [pow_succ,pow_mul,pow_two,mul_pow,sub_mul] using dvd_mul_of_dvd_left he x

abbrev mpFmt := (poly ⊗ₑ poly) ⊗ₑ bN
lemma Empow : Eff mpFmt poly (fun _ a => mpow a.1.1 a.1.2 a.2) := by
  have hp := (Efst (poly ⊗ₑ poly) bN).fst
  have hn := Esnd (poly ⊗ₑ poly) bN
  have hi := (hp.degree.app2 (Econst _ encUnary 0) (decide_eq encUnary)).cond (EzP _)
    (EmodP.comp ((EconstP.comp (Eone _)).pair hp))
  have hz := Efst (mpFmt ⊗ₑ poly) bit
  have hq := hz.fst.fst.fst
  have ht := EmulP.comp (hz.snd.pair hz.snd)
  have hst := (Esnd _ _).cond (EmodP.comp ((EmulP.comp (ht.pair hz.fst.fst.snd)).pair hq))
    (EmodP.comp (ht.pair hq))
  refine hn.powAny (A := mpFmt) (B := poly)
    (res := fun _ a i => mpow a.1.1 a.1.2 i)
    (step := fun _ a y b => if b then (y*y*a.1.2)%a.1.1 else (y*y)%a.1.1)
    hi hst (EpolyBound hp.degree) ?_ (fun _ _ _ _ => mpow_step _ _ _ _) ?_ (by intros;rfl)
  · intro w a; simp [mpow]
  · intro w a j
    apply (size_poly _ _).trans
    apply Nat.mul_le_mul_right
    unfold mpow
    split
    · simp
    next h => exact (deg_lt.mpr (degree_mod_lt _ (mt deg_eq_zero.mpr h))).le

abbrev rowFmt := poly ⊗ₑ poly

def gcStep (z : K[X] × K[X]) :=
  if deg z.1 = 0 then z else (z.2 % z.1,z.1)

variable [DecidableEq K]

lemma gc_inv (p q : K[X]) (i : ℕ) :
    let z := gcStep^[i] (p,q)
    (deg z.1 = 0 ∨ deg z.1+i ≤ deg p) ∧
    deg z.1 ≤ deg p + deg q ∧ deg z.2 ≤ deg p + deg q ∧
    EuclideanDomain.gcd z.1 z.2 = EuclideanDomain.gcd p q := by
  induction i with
  | zero => simp
  | succ i ih =>
    let z := gcStep^[i] (p,q)
    rw [Function.iterate_succ_apply']
    change (deg z.1 = 0 ∨ deg z.1+i ≤ deg p) ∧ deg z.1 ≤ deg p + deg q ∧
      deg z.2 ≤ deg p + deg q ∧ EuclideanDomain.gcd z.1 z.2 = EuclideanDomain.gcd p q at ih
    obtain ⟨hi,ha,hb,hg⟩ := ih
    change (deg (gcStep z).1 = 0 ∨ _) ∧ _
    rw [gcStep]
    split
    next h => exact ⟨.inl h,ha,hb,hg⟩
    next h =>
      have hm := deg_lt.mpr (degree_mod_lt z.2 (mt deg_eq_zero.mpr h))
      refine ⟨.inr ?_,hm.le.trans ha,ha,(EuclideanDomain.gcd_val _ _).symm.trans hg⟩
      dsimp;omega

lemma Egcd : Eff rowFmt poly (fun _ z => EuclideanDomain.gcd z.1 z.2) := by
  have hf := Efst poly poly
  have ht := Esnd rowFmt rowFmt
  have hs := (ht.fst.degree.app2 (Econst _ encUnary 0) (decide_eq encUnary)).cond ht
    ((EmodP.comp (ht.snd.pair ht.fst)).pair ht.fst)
  have hstep : Eff (rowFmt ⊗ₑ rowFmt) rowFmt (fun _ a => gcStep a.2) :=
    hs.congr (by intros; simp only [gcStep,decide_eq_true_eq])
  have hbd := EpolyBound (hf.degree.app2 (Esnd poly poly).degree unary_add)
  have hr := hf.degree.iter (A := rowFmt) (C := rowFmt) (f := fun _ _ => gcStep)
    (EId _) hstep (Eboth hbd)
  have hb : Eff rowFmt rowFmt (fun _ a => gcStep^[deg a.1] a) := by
    apply hr
    intro w a j _
    obtain ⟨_,ha,hb,_⟩ := gc_inv a.1 a.2 j
    exact szBoth ((size_poly _ _).trans (Nat.mul_le_mul_right _ ha))
      ((size_poly _ _).trans (Nat.mul_le_mul_right _ hb))
  refine hb.snd.congr ?_
  intro w a
  obtain ⟨hi,_,_,hg⟩ := gc_inv a.1 a.2 (deg a.1)
  change deg (gcStep^[deg a.1] a).1 = 0 ∨ deg (gcStep^[deg a.1] a).1 + deg a.1 ≤ deg a.1 at hi
  have he : (gcStep^[deg a.1] a).1 = 0 := deg_eq_zero.mp (by omega)
  change EuclideanDomain.gcd (gcStep^[deg a.1] a).1 (gcStep^[deg a.1] a).2 = _ at hg
  rw [he,EuclideanDomain.gcd_zero_left] at hg
  exact hg

variable [Fintype K]

def base (p : K[X]) :=
  if deg p = 0 then 1 else EuclideanDomain.gcd p (mpow p X (Fintype.card K) - X)

omit [DecidableEq K] in
lemma universal_ne : (X ^ Fintype.card K - X : K[X]) ≠ 0 :=
  FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card

lemma base_dvd (p : K[X]) : base p ∣ X ^ Fintype.card K - X := by
  rw [base];split
  · exact one_dvd _
  next h =>
    let d := EuclideanDomain.gcd p (mpow p X (Fintype.card K) - X)
    have ha : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
    have hb : d ∣ mpow p X (Fintype.card K) - X := EuclideanDomain.gcd_dvd_right _ _
    rw [mpow,if_neg h,EuclideanDomain.mod_eq_sub_mul_div] at hb
    have hc := dvd_add hb (dvd_mul_of_dvd_left ha (X ^ Fintype.card K / p))
    rw [show X^Fintype.card K - p * (X^Fintype.card K / p) - X + p * (X^Fintype.card K / p) =
      X^Fintype.card K - X from by ring] at hc
    exact hc

lemma base_ne (p : K[X]) : base p ≠ 0 := ne_zero_of_dvd_ne_zero universal_ne (base_dvd p)

lemma base_nd (p : K[X]) : (base p).natDegree ≤ p.natDegree := by
  rw [base];split
  · simp
  next h => exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (mt deg_eq_zero.mpr h)

lemma base_mem (p : K[X]) (x : K) : x ∈ (base p).roots ↔ x ∈ p.roots := by
  by_cases hp : p = 0
  · simp [base,hp]
  rw [mem_roots (base_ne _),mem_roots hp,← dvd_iff_isRoot,← dvd_iff_isRoot,base,
    if_neg (mt deg_eq_zero.mp hp)]
  refine ⟨fun h => h.trans (EuclideanDomain.gcd_dvd_left _ _),fun h => EuclideanDomain.dvd_gcd h ?_⟩
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,mpow_eval hp _ _ x (dvd_iff_isRoot.mp h),eval_X,
    FiniteField.pow_card,sub_self]

omit [DecidableEq K] in
lemma simple {p : K[X]} (h : p ∣ X ^ Fintype.card K - X) :
    p ≠ 0 ∧ p.roots.Nodup ∧ p.roots.card = p.natDegree := by
  have hr := FiniteField.roots_X_pow_card_sub_X K
  have hh := roots.le_of_dvd universal_ne h
  rw [hr] at hh
  have hs : (X ^ Fintype.card K - X : K[X]).Splits := by
    rw [splits_iff_card_roots,hr,← Finset.card_def,Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  exact ⟨ne_zero_of_dvd_ne_zero universal_ne h, (by obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp hh; exact (Multiset.nodup_add.mp (hu ▸ Finset.univ.nodup)).1),
    (hs.of_dvd universal_ne h).natDegree_eq_card_roots.symm⟩

def pieces (t p : K[X]) : List K[X] :=
  let d := EuclideanDomain.gcd p t
  let e := p/d
  if d.natDegree = 0 then [p] else if e.natDegree = 0 then [p] else [d,e]

omit [Fintype K] in
lemma pieces_prod (t p : K[X]) : (pieces t p).prod = p := by
  unfold pieces
  dsimp
  split
  · simp
  split
  · simp
  simp only [List.prod_cons,List.prod_nil,mul_one]
  exact EuclideanDomain.mul_div_cancel' (by intro hz; simp_all) (EuclideanDomain.gcd_dvd_left _ _)

omit [Fintype K] in
lemma pieces_div {p t q : K[X]} (h : q ∈ pieces t p) : q ∣ p := by
  simpa only [pieces_prod] using List.dvd_prod h

omit [Fintype K] in
lemma pieces_nonconst {p t q : K[X]} (h : q ∈ pieces t p) (hp : p.natDegree ≠ 0) :
    q.natDegree ≠ 0 := by
  unfold pieces at h
  dsimp at h
  split at h
  · simpa using (show q = p by simpa using h) ▸ hp
  split at h
  · obtain rfl : q = p := by simpa using h
    exact hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> assumption


omit [Fintype K] [DecidableEq K] in
lemma root_pos {p : K[X]} {x : K} (h : x ∈ p.roots) : p.natDegree ≠ 0 := by
  have hh : 0 < p.roots.card := Multiset.card_pos.mpr (by intro e; simp [e] at h)
  exact ne_of_gt (hh.trans_le (card_roots' _))

lemma pieces_test {p t q : K[X]} (hp : p ∣ X ^ Fintype.card K - X) (h : q ∈ pieces t p)
    {x y : K} (hx : x ∈ q.roots) (hy : y ∈ q.roots) :
    t.eval x = 0 ↔ t.eval y = 0 := by
  obtain ⟨hp',hd,_⟩ := simple hp
  let d := EuclideanDomain.gcd p t
  let e := p/d
  have hdv : d ∣ p := EuclideanDomain.gcd_dvd_left p t
  have hdn := ne_zero_of_dvd_ne_zero hp' hdv
  have he : d * e = p := EuclideanDomain.mul_div_cancel' hdn hdv
  have hr : p.roots = d.roots + e.roots :=
    (roots_mul (he ▸ hp' : d * e ≠ 0)) |>.symm ▸ (by rw [he])
  rw [hr] at hd
  have hdj : ∀ {a : K}, a ∈ d.roots → a ∉ e.roots := Multiset.disjoint_left.mp (Multiset.nodup_add.mp hd).2.2
  have hx' := Multiset.mem_of_le (roots.le_of_dvd hp' (pieces_div h)) hx
  have hy' := Multiset.mem_of_le (roots.le_of_dvd hp' (pieces_div h)) hy
  have hf (a : K) (ha : a ∈ p.roots) : t.eval a = 0 ↔ a ∈ d.roots := by
    change IsRoot t a ↔ _
    rw [mem_roots hdn,← dvd_iff_isRoot,← dvd_iff_isRoot]
    exact ⟨fun h => EuclideanDomain.dvd_gcd
      (dvd_iff_isRoot.mpr ((mem_roots hp').mp ha)) h,
      fun h => h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩
  rw [hf x hx',hf y hy']
  rw [hr,Multiset.mem_add] at hx' hy'
  change q ∈ (if d.natDegree = 0 then [p] else if e.natDegree = 0 then [p] else [d,e]) at h
  split at h
  next hh =>
    exact iff_of_false (fun h => root_pos h hh) (fun h => root_pos h hh)
  split at h
  next hh =>
    exact iff_of_true (hx'.resolve_right (fun h => root_pos h hh))
      (hy'.resolve_right (fun h => root_pos h hh))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact iff_of_true hx hy
  · exact iff_of_false (fun h => hdj h hx) (fun h => hdj h hy)

def refineBy (qs : List K[X]) (t : K[X]) := qs.flatMap (pieces t)
def factors (p : K[X]) (ts : List K[X]) := ts.foldl refineBy [base p]

omit [Fintype K] in
lemma refine_prod (qs : List K[X]) (t : K[X]) : (refineBy qs t).prod = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold refineBy at *
    rw [List.flatMap_cons,List.prod_append,pieces_prod,ih,List.prod_cons]

lemma fac_prod (p : K[X]) (ts : List K[X]) : (factors p ts).prod = base p := by
  induction ts using List.reverseRecOn with
  | nil => simp [factors]
  | append_singleton ts t ih =>
    unfold factors at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,refine_prod,ih]

lemma fac_dvd {p q : K[X]} {ts : List K[X]} (h : q ∈ factors p ts) : q ∣ base p := by
  simpa only [fac_prod] using List.dvd_prod h

lemma fac_simple {p q : K[X]} {ts : List K[X]} (h : q ∈ factors p ts) :
    q ≠ 0 ∧ q.roots.Nodup ∧ q.roots.card = q.natDegree :=
  simple ((fac_dvd h).trans (base_dvd _))

lemma fac_test {p q : K[X]} {ts : List K[X]} (h : q ∈ factors p ts)
    {x y : K} (hx : x ∈ q.roots) (hy : y ∈ q.roots) :
    ∀ t ∈ ts, t.eval x = 0 ↔ t.eval y = 0 := by
  induction ts using List.reverseRecOn generalizing q with
  | nil => simp
  | append_singleton ts a ih =>
    rw [show factors p (ts++[a]) = (factors p ts).flatMap (pieces a) by
      simp [factors,List.foldl_append,refineBy]] at h
    obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp h
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · have hle := roots.le_of_dvd (fac_simple hr).1 (pieces_div hh)
      exact ih hr (Multiset.mem_of_le hle hx) (Multiset.mem_of_le hle hy) t ht
    · obtain rfl : t = a := by simpa using ht
      exact pieces_test ((fac_dvd hr).trans (base_dvd _)) hh hx hy

omit [DecidableEq K] [Fintype K] in
lemma len_of_pos (qs : List K[X]) (hn : qs.prod ≠ 0) (hp : ∀ q ∈ qs, q.natDegree ≠ 0) :
    qs.length ≤ qs.prod.natDegree := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons,mul_ne_zero_iff] at hn
    specialize ih hn.2 (fun r hr => hp _ (by simp [hr]))
    have hq := hp q List.mem_cons_self
    rw [List.length_cons,List.prod_cons,natDegree_mul hn.1 hn.2]
    omega

lemma fac_len (p : K[X]) (ts : List K[X]) : (factors p ts).length ≤ p.natDegree + 1 := by
  by_cases hd : (base p).natDegree = 0
  · have h : factors p ts = [base p] := by
      induction ts using List.reverseRecOn with
      | nil => rfl
      | append_singleton ts t ih =>
        have hl := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (base p) t) (base_ne _)
        have hz : (EuclideanDomain.gcd (base p) t).natDegree = 0 := by omega
        rw [show factors p (ts++[t]) = refineBy (factors p ts) t by simp [factors,List.foldl_append],ih]
        simp [refineBy,pieces,hz]
    simp [h]
  have hp : ∀ q ∈ factors p ts, q.natDegree ≠ 0 := by
    induction ts using List.reverseRecOn with
    | nil => simpa [factors]
    | append_singleton ts t ih =>
      rw [show factors p (ts++[t]) = refineBy (factors p ts) t by simp [factors,List.foldl_append]]
      intro q hq
      obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp hq
      exact pieces_nonconst hh (ih _ hr)
  have hh := len_of_pos _ (by rw [fac_prod];exact base_ne p) hp
  rw [fac_prod] at hh
  exact hh.trans ((base_nd p).trans (Nat.le_succ _))

def value (q : K[X]) : K := 0 - q.coeff 0 * q.leadingCoeff⁻¹

def vals (qs : List K[X]) := (qs.filter (fun q => decide (q.natDegree = 1))).map value

def passed (qs : List K[X]) := decide ((qs.filter fun q => decide (1 < q.natDegree)).length = 0)

omit [DecidableEq K] [Fintype K] in
lemma passed_iff (qs : List K[X]) : passed qs = true ↔ ∀ q ∈ qs, q.natDegree ≤ 1 := by
  simp [passed,List.filter_eq_nil_iff]

omit [DecidableEq K] [Fintype K] in
lemma linear_mem {q : K[X]} (h : q.natDegree = 1) : value q ∈ q.roots := by
  have hn : q ≠ 0 := by intro e; simp [e] at h
  rw [mem_roots hn,IsRoot.def]
  have hd : q.degree = 1 := by rw [degree_eq_natDegree hn,h];simp
  rw [congrArg (eval (value q)) (eq_X_add_C_of_degree_eq_one hd)]
  simp [value]
  field_simp [leadingCoeff_ne_zero.mpr hn]
  ring

omit [DecidableEq K] [Fintype K] in
lemma vals_eq {qs : List K[X]} (h : passed qs = true) (hn : qs.prod ≠ 0) :
    (vals qs : Multiset K) = qs.prod.roots := by
  rw [passed_iff] at h
  induction qs with
  | nil => simp [vals]
  | cons q qs ih =>
    rw [List.prod_cons] at hn
    have hle := h q List.mem_cons_self
    specialize ih (fun r hr => h _ (by simp [hr])) (mul_ne_zero_iff.mp hn).2
    rw [List.prod_cons,roots_mul hn]
    by_cases hq : q.natDegree = 1
    · have hh := linear_mem hq
      have hc := card_roots' q
      have hc' : q.roots.card = 1 := by
        have hp : 0 < q.roots.card := Multiset.card_pos.mpr (by intro e;simp [e] at hh)
        omega
      obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp hc'
      rw [hx,Multiset.mem_singleton] at hh
      rw [hx,← ih,← hh]
      simp [vals,hq]
    · have hc : q.roots = 0 := Multiset.card_eq_zero.mp (by have := card_roots' q;omega)
      rw [hc,← ih]
      simp [vals,hq]

def compute (p : K[X]) (ts : List K[X]) := (passed (factors p ts),vals (factors p ts))

lemma success (p : K[X]) (ts : List K[X]) (h : (compute p ts).1 = true) :
    (compute p ts).2.Nodup ∧ (compute p ts).2.toFinset = p.roots.toFinset := by
  have hr : ((compute p ts).2 : Multiset K) = (base p).roots := by
    exact (vals_eq h (by rw [fac_prod];exact base_ne p)).trans (by rw [fac_prod])
  constructor
  · exact Multiset.coe_nodup.mp (hr ▸ (simple (base_dvd p)).2.1)
  · ext x
    rw [Multiset.mem_toFinset,List.mem_toFinset,← base_mem p,← hr,Multiset.mem_coe]

lemma collision (p : K[X]) (ts : List K[X]) (h : (compute p ts).1 = false) :
    ∃ x ∈ p.roots, ∃ y ∈ p.roots, x ≠ y ∧ ∀ t ∈ ts, t.eval x = 0 ↔ t.eval y = 0 := by
  have hn : ¬passed (factors p ts) = true := by change ¬(compute p ts).1 = true;simp [h]
  rw [passed_iff] at hn
  push Not at hn
  obtain ⟨q,hq,hd⟩ := hn
  have hs := fac_simple hq
  have hh : 1 < q.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hs.2.1,hs.2.2]
    exact hd
  obtain ⟨x,hx,y,hy,he⟩ := Finset.one_lt_card.mp hh
  rw [Multiset.mem_toFinset] at hx hy
  have hle := roots.le_of_dvd (base_ne _) (fac_dvd hq)
  exact ⟨x,(base_mem p x).mp (Multiset.mem_of_le hle hx),y,
    (base_mem p y).mp (Multiset.mem_of_le hle hy),he,fac_test hq hx hy⟩

lemma Enil (A B : Format) : Eff A (lst B) (fun _ _ => []) := ⟨_,const [],fun _ _ => rfl⟩
lemma Eff.cons {x : ∀ w, A.val w → B.val w} {xs : ∀ w, A.val w → List (B.val w)}
    (hx : Eff A B x) (hl : Eff A (lst B) xs) :
    Eff A (lst B) (fun w a => x w a :: xs w a) := by
  obtain ⟨x',hx',ex⟩ := hx
  obtain ⟨l',hl',el⟩ := hl
  refine ⟨_,(ComputableTidilyInPolyTime.cons B.enc).comp (hx'.prod hl'),fun w a => ?_⟩
  simp [Function.comp,ex,el,lst]

lemma Eff.flat {C : Format} {l : ∀ w, A.val w → List (B.val w)}
    {f : ∀ w, A.val w → B.val w → List (C.val w)}
    (hl : Eff A (lst B) l) (hf : Eff (A ⊗ₑ B) (lst C) (fun w z => f w z.1 z.2)) :
    Eff A (lst C) (fun w a => (l w a).flatMap (f w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨f',hf',ef⟩ := hf
  let X := encPair encD A.enc
  have hx := ComputableTidilyInPolyTime.fst X B.enc
  have hu := (ComputableTidilyInPolyTime.fst encD A.enc).comp hx
  have hv := (ComputableTidilyInPolyTime.snd encD A.enc).comp hx
  have hy := ComputableTidilyInPolyTime.snd X B.enc
  refine ⟨_,flatMapWithInput (encA := B.enc) (encB := C.enc) (encIn := X)
    (f := fun q b => f' (q.1,q.2,b)) hl' (hf'.comp (hu.prod (hv.prod hy))),
    fun w a => ?_⟩
  rw [el]
  change ((l w a).map _).flatMap _ = ((l w a).flatMap _).map _
  generalize l w a = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : f' (descr w,A.code w a,B.code w x) = (f w a x).map (C.code w) := ef w (a,x)
    simp only [List.map_cons,List.flatMap_cons,hh,List.map_append,ih]

lemma Ebase : Eff poly poly (fun _ p => base p) := by
  have hx := EXp.comp (Econst poly encUnary 1)
  have hm := Empow.comp (((EId poly).pair hx).pair (Ecard poly))
  have hg := Egcd.comp ((EId poly).pair (EsubP.comp (hm.pair hx)))
  have ht := (EId poly).degree.app2 (Econst _ encUnary 0) (decide_eq encUnary)
  refine (ht.cond (EconstP.comp (Eone _)) hg).congr ?_
  intros; simp [base]

lemma Epieces : Eff rowFmt (lst poly) (fun _ a => pieces a.1 a.2) := by
  have hp := Esnd poly poly
  have ht := Efst poly poly
  have hd := Egcd.comp (hp.pair ht)
  have he := EdivP.comp (hp.pair hd)
  have hz := Econst rowFmt encUnary 0
  have h1 := hd.natDeg.app2 hz (decide_eq encUnary)
  have h2 := he.natDeg.app2 hz (decide_eq encUnary)
  have hs := hp.cons (Enil _ _)
  refine (h1.cond hs (h2.cond hs (hd.cons (he.cons (Enil _ _))))).congr ?_
  intros; simp only [pieces,decide_eq_true_eq]

abbrev many := lst poly
abbrev splitFmt := poly ⊗ₑ many

lemma Efac : Eff splitFmt many (fun _ z => factors z.1 z.2) := by
  have hp := Efst poly many
  have ht := Esnd poly many
  have hi := (Ebase.comp hp).cons (Enil _ _)
  let S := (splitFmt ⊗ₑ many) ⊗ₑ poly
  have hs : Eff S many (fun _ a => refineBy a.1.2 a.2) :=
    (Efst (splitFmt ⊗ₑ many) poly).snd.flat (A := S) (B := poly) (C := poly)
      (f := fun _ a => pieces a.2) (Epieces.comp ((Efst S poly).snd.pair (Esnd _ _)))
  have hl := hp.natDeg.app2 (Econst _ encUnary 1) unary_add
  have hb := ((Econst _ encUnary 2).app2 (EpolyBound hl) unary_mul).app2 (Econst _ encUnary 1) unary_add
  refine ht.fold (A := splitFmt) (B := poly) (C := many)
    (f := fun _ _ => refineBy) hi hs (hl.app2 hb unary_mul) ?_
  intro w a xs _
  have he : size many w (factors a.1 xs) ≤
      (a.1.natDegree+1) * (2*((a.1.natDegree+1)*(2*width w+1))+1) := by
    let l := (factors a.1 xs).map (poly.code w)
    refine (length_encList_le poly.enc l (b := (a.1.natDegree+1)*(2*width w+1)) ?_).trans ?_
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      apply (size_poly w q).trans
      apply Nat.mul_le_mul_right
      rw [d_eq (fac_simple hq).1]
      exact Nat.succ_le_succ ((natDegree_le_of_dvd (fac_dvd hq) (base_ne _)).trans (base_nd _))
    · exact Nat.mul_le_mul_right _ (by simpa [l] using fac_len a.1 xs)
  exact he


lemma Ecompute : Eff splitFmt (bit ⊗ₑ lst elt) (fun _ z => compute z.1 z.2) := by
  have hq := Esnd splitFmt poly
  have h1 := Econst (splitFmt ⊗ₑ poly) encUnary 1
  have hn := Efac.filter (A := splitFmt) (B := poly) (f := fun _ _ q => decide (1 < q.natDegree))
    (h1.app2 hq.natDeg unary_lt)
  have hp := hn.len.app2 (Econst _ encUnary 0) (decide_eq encUnary)
  have hf := Efac.filter (A := splitFmt) (B := poly) (f := fun _ _ q => decide (q.natDegree = 1))
    (hq.natDeg.app2 h1 (decide_eq encUnary))
  have hc := hq.coeff (Econst _ encUnary 0)
  have hv := Esub.comp ((Ezero _).pair (Emul.comp (hc.pair (Einv.comp hq.lead))))
  exact hp.pair (hf.map (A := splitFmt) (B := poly) (C := elt) (f := fun _ _ => value) hv)

end
end FuzzyExtractors.ImprovedJSFull.Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform Polynomial

theorem solution :
    ∃ f : ∀ w : W, Polynomial w.F × List (Polynomial w.F) → Bool × List w.F,
      Eff (poly ⊗ₑ lst poly) (bit ⊗ₑ lst elt) f ∧
      ∀ (w : W) (p : Polynomial w.F) (ts : List (Polynomial w.F)),
      let z := f w (p,ts)
      (z.1 = true → z.2.Nodup ∧ z.2.toFinset = p.roots.toFinset) ∧
      (z.1 = false → ∃ x ∈ p.roots, ∃ y ∈ p.roots, x ≠ y ∧
        ∀ t ∈ ts, t.eval x = 0 ↔ t.eval y = 0) := by
  exact ⟨fun _ z => compute z.1 z.2,Ecompute,fun _ p ts => ⟨success p ts,collision p ts⟩⟩
