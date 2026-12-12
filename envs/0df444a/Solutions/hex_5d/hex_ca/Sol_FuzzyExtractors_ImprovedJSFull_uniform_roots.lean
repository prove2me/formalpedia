-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.uniform_roots
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T04:59:10.765941+00:00
-- url     : https://prove2.me/submissions/e80d49fd-ecd7-402b-b9b8-12dad6dfa7cd

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
import Theorems.hex_8b.hex_26.Thm_FuzzyExtractors_ImprovedJSFull_uniform_split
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


def tracePoly (k : ℕ) : K[X] := (fun r : K[X] => r*r + X)^[k] 0

lemma trace_succ (k : ℕ) :
    (tracePoly (k+1) : K[X]) = tracePoly k * tracePoly k + X :=
  Function.iterate_succ_apply' _ _ _

lemma trace_bound (k : ℕ) : 2 * (tracePoly k : K[X]).natDegree ≤ 2^k := by
  induction k with
  | zero => simp [tracePoly]
  | succ k ih =>
    rw [trace_succ,pow_succ]
    have h := natDegree_add_le ((tracePoly k : K[X]) * tracePoly k) X
    rw [natDegree_X] at h
    have hm := natDegree_mul_le (p := (tracePoly k : K[X])) (q := tracePoly k)
    have hw := Nat.one_le_pow k 2 (by decide)
    omega

lemma trace_id (h : (2 : K) = 0) (k : ℕ) :
    (tracePoly k : K[X]) * (tracePoly k - 1) = X^(2^k) - X := by
  induction k with
  | zero => simp [tracePoly]
  | succ k ih =>
    have hz : (2 : K[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) h
    let t : K[X] := tracePoly k
    have he : X^(2^k) = t*(t-1)+X := by exact sub_eq_iff_eq_add.mp ih.symm
    rw [trace_succ,pow_succ,pow_mul,he]
    change (t*t+X)*(t*t+X-1) = _
    linear_combination (t^3+t*X-t^2)*hz

def separator (w : W) : w.F[X] := if w.P.p = 2 then tracePoly w.P.k else
  X ^ (Fintype.card w.F / 2) - 1

lemma separator_bal (w : W) :
    ∃ u : w.F[X], separator w * u = X^(Fintype.card w.F) - X ∧
      3*(separator w).natDegree ≤ 2*Fintype.card w.F ∧ 3*u.natDegree ≤ 2*Fintype.card w.F := by
  rw [separator]
  split
  next hp =>
    have hz : (2 : w.F) = 0 := by
      have hs : (w.P.p : w.F) = 0 := by
        simpa only [map_natCast,map_zero] using congrArg w.P.scalar (show (↑w.P.p : ZMod w.P.p) = 0 from ZMod.natCast_self _)
      simpa [hp] using hs
    rw [w.P.cardinality,hp]
    refine ⟨tracePoly _ - 1,trace_id hz _,?_⟩
    have h := trace_bound (K := w.F) w.P.k
    have hg := natDegree_sub_le (tracePoly w.P.k : w.F[X]) 1
    rw [natDegree_one] at hg
    omega
  next hp =>
    let m := Fintype.card w.F / 2
    have hodd : Odd (Fintype.card w.F) := by
      rw [w.P.cardinality]
      exact (w.P.prime.odd_of_ne_two hp).pow
    obtain ⟨b,hb⟩ := hodd
    have hn : 1 < Fintype.card w.F := Fintype.one_lt_card
    have he : Fintype.card w.F = m*2+1 := by unfold m;omega
    refine ⟨(X^m+1)*X,?_,?_⟩
    · conv_rhs => rw [he,pow_succ,pow_mul]
      change (X^m-1)*((X^m+1)*X) = _
      ring
    · have h := natDegree_sub_le (X^m : w.F[X]) 1
      have h' := natDegree_add_le (X^m : w.F[X]) 1
      have hh := natDegree_mul_le (p := (X^m+1 : w.F[X])) (q := X)
      rw [natDegree_X_pow,natDegree_one] at h h'
      rw [natDegree_X] at hh
      change 3*(X^m-1 : w.F[X]).natDegree ≤ _ ∧ _
      omega

def black (w : W) := Finset.univ.filter fun x => (separator w).eval x = 0
def white (w : W) := Finset.univ.filter fun x => (separator w).eval x ≠ 0

lemma bal (w : W) :
    Fintype.card w.F ≤ 3*(black w).card ∧ Fintype.card w.F ≤ 3*(white w).card := by
  obtain ⟨u,hu,hd,hd'⟩ := separator_bal w
  have hn := FiniteField.X_pow_card_sub_X_ne_zero w.F (Fintype.one_lt_card : 1 < Fintype.card w.F)
  rw [← hu,mul_ne_zero_iff] at hn
  have hb : black w = (separator w).roots.toFinset := by
    ext; simp [black,mem_roots hn.1,IsRoot.def]
  have hw : white w ⊆ u.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hn.2,IsRoot.def]
    have h := congrArg (eval x) hu
    rw [eval_mul,eval_sub,eval_pow,eval_X,FiniteField.pow_card,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (Finset.mem_filter.mp hx).2
  have h1 := Multiset.toFinset_card_le (separator w).roots
  have h2 := (Finset.card_le_card hw).trans (Multiset.toFinset_card_le u.roots)
  have hg : (black w).card + (white w).card = Fintype.card w.F := by
    rw [black,white,Finset.card_filter_add_card_filter_not,Finset.card_univ]
  rw [hb] at hg ⊢
  have := card_roots' (separator w)
  have := card_roots' u
  omega
variable {γ : Type} {E : γ ↪ List Bool}
def write (k w : ℕ) (f : ℕ → ℕ) := (List.range k).flatMap fun i => fixedBits w (f i)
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

@[fun_prop] lemma pt_write {k w : γ → ℕ} {f : γ → ℕ → ℕ}
    (hk : ComputableTidilyInPolyTime k E encUnary)
    (hw : ComputableTidilyInPolyTime w E encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair E encUnary) encNat) :
    ComputableTidilyInPolyTime (fun a => write (k a) (w a) (f a)) E encBits := by
  apply flatMapToBitsWithInput (enc := encUnary)
    (f := fun a i => fixedBits (w a) (f a i)) (list := fun a => List.range (k a))
  · exact ComputableTidilyInPolyTime.range.comp hk
  · exact pt_fixed (hw.comp (fst _ _)) hf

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


def fromNat (w : W) (v : ℕ) : w.F :=
  w.P.coordinates.symm fun i => ⟨(v / w.P.p^i.val) % w.P.p,Nat.mod_lt _ w.P.prime.pos⟩

lemma digits_inj (p k a b : ℕ) (ha : a < p^k) (hb : b < p^k)
    (h : ∀ i < k, a / p^i % p = b / p^i % p) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb;omega
  | succ k ih =>
    have hp : 0 < p := by by_contra! h; simp [show p=0 by omega] at ha
    have he : a%p=b%p := by simpa using h 0 (by omega)
    have hd := ih (a/p) (b/p)
      ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using ha))
      ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using hb))
      (fun i hi => by simpa [Nat.div_div_eq_div_mul,pow_succ',hi] using h (i+1) (by omega))
    exact (Nat.mod_add_div a p).symm.trans (by rw [he,hd,Nat.mod_add_div])

lemma fromNat_surj (w : W) (a : w.F) :
    ∃ v : Fin (Fintype.card w.F), fromNat w v.val = a := by
  let f (v : Fin (Fintype.card w.F)) := fromNat w v.val
  suffices Function.Bijective f from this.2 a
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro v u he
  apply Fin.ext
  apply digits_inj w.P.p w.P.k _ _ (w.P.cardinality ▸ v.isLt) (w.P.cardinality ▸ u.isLt)
  intro i hi
  exact congrArg Fin.val (congrFun (w.P.coordinates.symm.injective he) ⟨i,hi⟩)

lemma Efrom : Eff bN elt (fun w n => fromNat w n) := by
  let f (z : D × ℕ) := write z.1.2.1 z.1.2.2.1 fun i => z.2 / z.1.1^i % z.1.1
  have hf : ComputableTidilyInPolyTime f (encPair encD encNat) encBits := by
    unfold f; fun_prop
  refine ⟨f,hf,?_⟩
  intro w v
  change write w.P.k w.P.digitWidth _ = w.P.encodeElement (fromNat w v)
  rw [fromNat,Presentation.encodeElement,Equiv.apply_symm_apply,write,List.ofFn_eq_map,List.flatMap_map]
  have h : (List.finRange w.P.k).map Fin.val = List.range w.P.k := by
    apply List.ext_getElem <;> simp
  rw [← h,List.flatMap_map]
  rfl

def bits (w : W) := (Fintype.card w.F).size

def pick (w : W) (v : Bits) := fromNat w (ofBits v)

lemma pick_surj (w : W) (a : w.F) :
    ∃ v : Fin (bits w) → Bool, pick w (List.ofFn v) = a := by
  obtain ⟨i,hi⟩ := fromNat_surj w a
  refine ⟨fun j => i.val.testBit j.val,?_⟩
  change fromNat w (ofBits (fixedBits (bits w) i.val)) = a
  rw [decode (bits w) _ (i.isLt.trans (Nat.lt_size_self _)),hi]

lemma bits_bound (w : W) : 2^bits w ≤ 2*Fintype.card w.F := by
  have hp : 0 < bits w := Nat.size_pos.mpr Fintype.card_pos
  have h : 2^(bits w - 1) ≤ Fintype.card w.F := by
    by_contra! h
    have : bits w ≤ bits w - 1 := Nat.size_le.mpr h
    omega
  conv_lhs => rw [← Nat.sub_add_cancel hp,pow_succ']
  exact Nat.mul_le_mul_left 2 h


def rStep (p y t : K[X]) := if deg p = 0 then 0 else (t*t+y)%p

lemma rStep_size (p y : K[X]) (i : ℕ) : deg ((rStep p y)^[i] 0) ≤ deg p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',rStep]
    split
    · simp
    rename_i h
    have hp : p ≠ 0 := mt deg_eq_zero.mpr h
    exact (deg_lt.mpr (degree_mod_lt _ hp)).le

lemma rStep_eval {p : K[X]} (hp : p ≠ 0) {a : K} (ha : p.eval a = 0) (y : K[X]) (k : ℕ) :
    ((rStep p y)^[k] 0).eval a = (tracePoly k).eval (y.eval a) := by
  induction k with
  | zero => simp [tracePoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply',rStep,if_neg (mt deg_eq_zero.mp hp),EuclideanDomain.mod_eq_sub_mul_div,trace_succ]
    simp only [eval_sub,eval_mul,eval_add,ha,zero_mul,sub_zero,ih,eval_X]

def evaluateTest (w : W) (p y : w.F[X]) :=
  if deg p = 0 then (0 : w.F[X])
  else if w.P.p = 2 then (rStep p y)^[w.P.k] 0 else
    mpow p y (Fintype.card w.F/2) - 1

def affine (w : W) (v : Bits) :=
  C (pick w (v.take (bits w))) * X + C (pick w (v.drop (bits w)))

def test (w : W) (p : w.F[X]) (v : Bits) := evaluateTest w p (affine w v)

lemma test_ok (w : W) (p : w.F[X]) (a : w.F) (ha : a ∈ p.roots) (v : Bits) :
    (test w p v).eval a = (separator w).eval ((affine w v).eval a) := by
  have hp : p ≠ 0 := by intro h; simp [h] at ha
  have he : p.eval a = 0 := (mem_roots hp).mp ha
  simp only [test,evaluateTest,deg_eq_zero,if_neg hp,separator]
  split
  · exact rStep_eval hp he _ _
  · simp [mpow_eval hp _ _ _ he]

abbrev block (w : W) := bits w + bits w

lemma ofAppend {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) :
    List.ofFn (Fin.appendEquiv m n (a,b)) = List.ofFn a ++ List.ofFn b := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    exact Fin.append_left a b i
  · congr 1
    funext i
    exact Fin.append_right a b i

lemma affine_surj (w : W) (a b : w.F) (hab : a ≠ b) (x y : w.F) :
    ∃ v : Fin (block w) → Bool,
      (affine w (List.ofFn v)).eval a = x ∧ (affine w (List.ofFn v)).eval b = y := by
  let m := (x-y)/(a-b)
  let c := x-m*a
  obtain ⟨u,hu⟩ := pick_surj w m
  obtain ⟨v,hv⟩ := pick_surj w c
  refine ⟨Fin.appendEquiv _ _ (u,v),?_⟩
  have ha : (List.ofFn u ++ List.ofFn v).take (bits w) = List.ofFn u := by simp
  have hb : (List.ofFn u ++ List.ofFn v).drop (bits w) = List.ofFn v := by simp
  simp only [ofAppend,affine,ha,hb,hu,hv]
  simp only [eval_add,eval_mul,eval_C,eval_X,c]
  constructor
  · ring
  · unfold m; field_simp [sub_ne_zero.mpr hab];ring

open scoped Classical

def count (b : ℕ) (P : Bits → Prop) : ℝ :=
  ∑ v : Fin b → Bool, if P (List.ofFn v) then (1:ℝ) else 0

lemma count_card (b : ℕ) (P : Bits → Prop) : count b P =
    (Fintype.card {v : Fin b → Bool // P (List.ofFn v)} : ℝ) := by
  simp [count,Fintype.card_subtype]

lemma count_nn (b : ℕ) (P : Bits → Prop) : 0 ≤ count b P := by
  rw [count_card]
  positivity

lemma count_add (b : ℕ) (P : Bits → Prop) :
    count b P + count b (fun x => ¬P x) = 2^b := by
  unfold count
  rw [← Finset.sum_add_distrib]
  trans ∑ _ : Fin b → Bool, (1:ℝ)
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hp : P (List.ofFn v) <;> simp [hp]
  · simp

def clash (w : W) (p : w.F[X]) (x y : w.F) (v : Bits) :=
  (test w p v).eval x = 0 ↔ (test w p v).eval y = 0

lemma clash_bound (w : W) (p : w.F[X]) {x y : w.F}
    (hx : x ∈ p.roots) (hy : y ∈ p.roots) (hxy : x ≠ y) :
    count (block w) (clash w p x y) ≤ (39/40) * 2^(block w) := by
  let D := {v : Fin (block w) → Bool // ¬clash w p x y (List.ofFn v)}
  let pair (v : D) := ((affine w (List.ofFn v.val)).eval x,(affine w (List.ofFn v.val)).eval y)
  have hit (z : black w × white w) : ∃ v : D, pair v = (z.1.val,z.2.val) := by
    obtain ⟨u,hu,hv⟩ := affine_surj w x y hxy z.1 z.2
    have h : ¬clash w p x y (List.ofFn u) := by
      rw [clash,test_ok _ _ x hx,test_ok _ _ y hy,hu,hv]
      exact fun e => (Finset.mem_filter.mp z.2.property).2 (e.mp (Finset.mem_filter.mp z.1.property).2)
    exact ⟨⟨u,h⟩,Prod.ext hu hv⟩
  choose f hf using hit
  have hfi : Function.Injective f := by
    intro a b h
    have e := (hf a).symm.trans ((congrArg pair h).trans (hf b))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have hle := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hle
  obtain ⟨hb,hw⟩ := bal w
  have hm := Nat.mul_le_mul hb hw
  have hs := Nat.mul_le_mul (bits_bound w) (bits_bound w)
  have hc : 2^block w ≤ 40 * Fintype.card D := by
    change 2^(bits w+bits w) ≤ _
    rw [pow_add];nlinarith
  have hr : (2:ℝ)^block w ≤ 40 * count (block w) (fun v => ¬clash w p x y v) := by
    rw [count_card]
    norm_cast
    convert hc using 3
  linarith only [hr,count_add (block w) (clash w p x y)]

def slices (b r : ℕ) (v : Bits) :=
  (List.range r).map fun i => (v.drop (i*b)).take b

lemma slices_succ (b r : ℕ) (v u : Bits) (hv : v.length = r*b) :
    slices b (r+1) (v++u) = slices b r v ++ [u.take b] := by
  rw [slices,slices,List.range_succ,List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by rw [hv];exact Nat.mul_le_mul_right _ h.le)]
    exact List.take_append_of_le_length (by
      rw [List.length_drop,hv]
      have h' := Nat.mul_le_mul_right b h
      rw [Nat.succ_mul] at h'
      omega)
  · simp [← hv]

def miss (b r : ℕ) (P : Bits → Prop) (v : Bits) := ∀ z ∈ slices b r v, P z

lemma miss_count (b r : ℕ) (P : Bits → Prop) :
    count (r*b) (miss b r P) = (count b P)^r := by
  induction r with
  | zero => simp [count,miss,slices]
  | succ r ih =>
    rw [Nat.succ_mul,pow_succ,← ih]
    unfold count
    rw [← (Fin.appendEquiv (r*b) b).sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ofAppend]
    have hm : miss b (r+1) P (List.ofFn u ++ List.ofFn v) ↔
        miss b r P (List.ofFn u) ∧ P (List.ofFn v) := by
      have hh : (List.ofFn v).take b = List.ofFn v := List.take_of_length_le (by simp)
      simp only [miss,slices_succ b r (List.ofFn u) (List.ofFn v) (by simp),hh,List.mem_append,
        List.mem_singleton]; grind
    simp only [hm]
    split_ifs <;> simp_all


def reps (s : ℕ) := 80*(s+1)*(s+1)

lemma shrink (s : ℕ) : s*(s:ℝ)*(39/40)^reps s ≤ 1/2 := by
  have ha := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/39 by norm_num) (reps s)
  have hb : (s:ℝ)*s ≤ (1/2)*(1+1/39)^reps s := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/2))
    unfold reps;push_cast;nlinarith
  apply (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (39/40)^reps s)).trans
  rw [mul_assoc,← mul_pow]
  norm_num

omit [Field K] in
lemma union_bound {b : ℕ} (P : Bits → Prop) (s : Finset K) (Q : K → K → Bits → Prop)
    (M : ℝ) (hM : 0 ≤ M) (hq : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → count b (Q x y) ≤ M)
    (h : ∀ v, P v → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Q x y v) :
    count b P ≤ (s.card:ℝ)*s.card*M := by
  let weight (v : Fin b → Bool) (x y : K) :=
    if x ≠ y ∧ Q x y (List.ofFn v) then (1:ℝ) else 0
  have hw (v : Fin b → Bool) (x y : K) : 0 ≤ weight v x y := by unfold weight;positivity
  trans ∑ x ∈ s, ∑ y ∈ s, ∑ v, weight v x y
  · simp_rw [← Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases hv : P (List.ofFn v)
    · obtain ⟨x,hx,y,hy,hne,hq'⟩ := h _ hv
      have hu : weight v x y = 1 := if_pos ⟨hne,hq'⟩
      rw [if_pos hv,← hu]
      exact (Finset.single_le_sum (fun z _ => hw v x z) hy).trans
        (Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun l _ => hw v z l)) hx)
    · rw [if_neg hv]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw v x y
  · trans ∑ _ ∈ s, ∑ _ ∈ s, M
    · refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      by_cases he : x = y
      · simpa [weight,he] using hM
      · simpa [count,weight,he] using hq x hx y hy he
    · simp [mul_assoc]

def tests (w : W) (p : w.F[X]) (s : ℕ) (v : Bits) :=
  (slices (block w) (reps s) v).map (test w p)

lemma failure_bound (w : W) (p : w.F[X]) (s : ℕ) (hs : p.natDegree ≤ s)
    (P : Bits → Prop)
    (h : ∀ v, P v → ∃ x ∈ p.roots, ∃ y ∈ p.roots, x ≠ y ∧
        ∀ t ∈ tests w p s v, t.eval x = 0 ↔ t.eval y = 0) :
    count (reps s * block w) P / 2^(reps s * block w) ≤ 1/2 := by
  let b := block w
  let r := reps s
  let M : ℝ := ((39/40)*2^b)^r
  have hM : 0 ≤ M := by unfold M;positivity
  have he : count (r*b) P ≤ (p.roots.toFinset.card:ℝ)*p.roots.toFinset.card*M := by
    apply union_bound P p.roots.toFinset (fun x y => miss b r (clash w p x y)) M hM
    · intro x hx y hy hne
      rw [Multiset.mem_toFinset] at hx hy
      rw [miss_count]
      exact pow_le_pow_left₀ (count_nn _ _) (clash_bound w p hx hy hne) r
    · intro v hv
      obtain ⟨x,hx,y,hy,hne,hc⟩ := h v hv
      exact ⟨x,Multiset.mem_toFinset.mpr hx,y,Multiset.mem_toFinset.mpr hy,hne,
        fun z hz => hc _ (List.mem_map_of_mem hz)⟩
  have hle : (p.roots.toFinset.card:ℝ) ≤ s := by
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hs)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(r*b))).mpr
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hle) hM).trans
  rw [show M = (39/40)^r * 2^(r*b) by unfold M;rw [mul_pow,← pow_mul,Nat.mul_comm b r],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shrink s) (by positivity)

abbrev pairFmt := poly ⊗ₑ poly

lemma Ebits (A : Format) : Eff A uN (fun w _ => bits w) :=
  (Ecard A).app ComputableInPolyTime.binary_size.tidy

lemma Eprime (A : Format) : Eff A bN (fun w _ => w.P.p) :=
  ⟨_,(fst encD A.enc).fst',fun _ _ => rfl⟩

lemma Ek (A : Format) : Eff A uN (fun w _ => w.P.k) :=
  ⟨_,(fst encD A.enc).snd'.fst',fun _ _ => rfl⟩

lemma ErStep : Eff (pairFmt ⊗ₑ poly) poly (fun _ a => rStep a.1.1 a.1.2 a.2) := by
  have hp := (Efst pairFmt poly).fst
  have hu := (Efst pairFmt poly).snd
  have ht := Esnd pairFmt poly
  have hz := hp.degree.app2 (Econst _ encUnary 0) (decide_eq encUnary)
  have hsq := EmulP.comp (ht.pair ht)
  refine (hz.cond (EzP _) (EmodP.comp ((Eplus.comp (hsq.pair hu)).pair hp))).congr ?_
  intros; simp only [rStep,decide_eq_true_eq]

lemma Eevaluate : Eff pairFmt poly (fun w z => evaluateTest w z.1 z.2) := by
  have hp := Efst poly poly
  have hr := (Ek pairFmt).iter (A := pairFmt) (C := poly)
    (f := fun _ a => rStep a.1 a.2) (EzP _) ErStep (EpolyBound hp.degree)
    (fun w a i _ => (size_poly _ _).trans (Nat.mul_le_mul_right _ (rStep_size a.1 a.2 i)))
  have hn := (Ecard pairFmt).app2 (Econst _ encNat 2) binary_div
  have hq := Empow.comp ((EId pairFmt).pair hn)
  have ho := EsubP.comp (hq.pair (EconstP.comp (Eone _)))
  have hz := hp.degree.app2 (Econst _ encUnary 0) (decide_eq encUnary)
  have he := (Eprime pairFmt).app2 (Econst _ encNat 2) (decide_eq encNat)
  refine (hz.cond (EzP _) (he.cond hr ho)).congr ?_
  intros; simp only [evaluateTest,decide_eq_true_eq,map_one]

lemma Eff.take {f : ∀ w, A.val w → Bits} {n : ∀ w, A.val w → ℕ}
    (hf : Eff A str f) (hn : Eff A uN n) :
    Eff A str (fun w a => (f w a).take (n w a)) := by
  obtain ⟨f',hf',ef⟩ := hf
  obtain ⟨n',hn',en⟩ := hn
  refine ⟨_,bitsTakeWithInput hf' hn',fun w a => ?_⟩
  rw [ef,en];rfl

lemma Eff.drop {f : ∀ w, A.val w → Bits} {n : ∀ w, A.val w → ℕ}
    (hf : Eff A str f) (hn : Eff A uN n) :
    Eff A str (fun w a => (f w a).drop (n w a)) := by
  obtain ⟨f',hf',ef⟩ := hf
  obtain ⟨n',hn',en⟩ := hn
  refine ⟨_,bitsDropWithInput hf' hn',fun w a => ?_⟩
  rw [ef,en];rfl

lemma Eaffine : Eff str poly (fun w v => affine w v) := by
  have hx := (EId str).take (Ebits _)
  have hy := (EId str).drop (Ebits _)
  have hm := Emono.comp ((Econst str encUnary 1).pair (Efrom.comp (hx.app bitsToNat)))
  have hc := EconstP.comp (Efrom.comp (hy.app bitsToNat))
  refine (Eplus.comp (hm.pair hc)).congr ?_
  intros;simp [affine,pick]

abbrev rootFmt := poly ⊗ₑ uN ⊗ₑ str

lemma Etests : Eff rootFmt (lst poly) (fun w a => tests w a.1 a.2.1 a.2.2) := by
  have hs := (Esnd poly (uN ⊗ₑ str)).fst
  have ht := hs.app2 (Econst _ encUnary 1) unary_add
  have hr := ((Econst _ encUnary 80).app2 ht unary_mul).app2 ht unary_mul
  have hz := Efst rootFmt uN
  have hi := Esnd rootFmt uN
  have hb := (Ebits (rootFmt ⊗ₑ uN)).app2 (Ebits _) unary_add
  have hu := (hz.snd.snd.drop (hi.app2 hb unary_mul)).take hb
  have hf := Eevaluate.comp (hz.fst.pair (Eaffine.comp hu))
  refine (hr.range.map (A := rootFmt) (B := uN) (C := poly)
    (f := fun w a i => test w a.1 ((a.2.2.drop (i*block w)).take (block w))) hf).congr ?_
  intros; simp [tests,slices,List.map_map,Function.comp_def,reps]

end
end FuzzyExtractors.ImprovedJSFull.Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform FuzzyExtractors.ImprovedJSFull Polynomial

theorem solution :
    ∃ f : ∀ w : W, Polynomial w.F × ℕ × Bits → Bool × List w.F,
      Eff (poly ⊗ₑ uN ⊗ₑ str) (bit ⊗ₑ lst elt) f ∧
      ∀ (w : W) (p : Polynomial w.F) (s : ℕ), p.natDegree ≤ s →
      let b := (Fintype.card w.F).size
      let n := 80*(s+1)*(s+1)*(b+b)
      ((∑ v : Fin n → Bool, if (f w (p,s,List.ofFn v)).1 = false then (1:ℝ) else 0) /
        (2:ℝ)^n ≤ 1/2) ∧
      ∀ v : Bits, (f w (p,s,v)).1 = true →
        (f w (p,s,v)).2.Nodup ∧ (f w (p,s,v)).2.toFinset = p.roots.toFinset := by
  obtain ⟨g,hg,hs⟩ := uniform_split
  let f (w : W) (a : w.F[X] × ℕ × Bits) := g w (a.1,tests w a.1 a.2.1 a.2.2)
  refine ⟨f,hg.comp ((Efst poly (uN ⊗ₑ str)).pair Etests),?_⟩
  intro w p s hp
  refine ⟨?_,fun v => (hs w p _).1⟩
  have he := failure_bound w p s hp (fun v => (f w (p,s,v)).1 = false)
    (fun v => (hs w p _).2)
  unfold count at he
  convert he using 2
  apply Finset.sum_congr rfl
  intro v _
  congr
  rfl
