-- Prove2me | solution 1 for SignFreeOracle.Separation.ExplicitBase.program_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:21.104781+00:00
-- url     : https://prove2.me/submissions/e90b1c07-8117-4482-800f-e13c97ceb437

import Mathlib
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004
import Definitions.hex_db.hex_44.Def_SignFreeOracle_Separation_ExplicitBase

set_option autoImplicit false


section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting

namespace TimeBound

theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

attribute [instance] Procedure.finite Procedure.decEq

end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩
theorem of_eq {g : A → B} (hf : Feasible ca cb f) (h : ∀ a,f a=g a) : Feasible ca cb g := by
  have : f=g := funext h
  simpa only [this] using hf

theorem branch {f g : A → B} (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.branch q⟩
theorem cond {c : A → Bool} {f g : A → B} (hc : Feasible ca boolCode c)
    (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible ca cb (fun a => if c a then f a else g a) :=
  (hf.branch hg).comp (hc.pair (id ca))

theorem iterate {f : A → A} (hf : Feasible ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Feasible (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  obtain ⟨p⟩ := hf; exact ⟨p.iterate Q hQ⟩

theorem appendWord : Feasible (pairCode _root_.id _root_.id) _root_.id
    (fun a : List Bool×List Bool => a.1++a.2) := ⟨Procedure.appendWord⟩
theorem reverseWord : Feasible _root_.id _root_.id (List.reverse : List Bool → List Bool) :=
  ⟨Procedure.reverseWord⟩

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

theorem unaryAdd : Feasible (pairCode unaryCode unaryCode) unaryCode (fun a => a.1+a.2) := by
  exact appendWord.recode _ _ _ (fun a => (unaryCode a.1,unaryCode a.2))
    (by intro a; rfl) (by intro a; simp only [unaryCode,id_eq,List.replicate_append_replicate])

end Feasible
end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

theorem listCons (ca : A → List Bool) :
    Feasible (pairCode ca (listCode ca)) (listCode ca) (fun a => a.1::a.2) :=
  (id (pairCode ca (listCode ca))).recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem listSingleton (ca : A → List Bool) : Feasible ca (listCode ca) (fun a => [a]) :=
  (listCons ca).comp ((id ca).pair (const ca (listCode ca) []))

theorem listAppend (ca : A → List Bool) :
    Feasible (pairCode (listCode ca) (listCode ca)) (listCode ca) (fun a => a.1++a.2) :=
  appendWord.recode _ _ _ (fun a => (listCode ca a.1,listCode ca a.2))
    (by intro a; rfl) (by intro a; exact (listCode_append ca a.1 a.2).symm)

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem unarySucc : Feasible unaryCode unaryCode Nat.succ := by
  exact (unaryAdd.comp ((id unaryCode).pair (const unaryCode unaryCode 1))).of_eq
    (by intro n; rfl)

end Feasible

lemma tableStep_iterate_fields {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) (j : ℕ) :
    ((tableStep f)^[j] a).1 = a.1 ∧ ((tableStep f)^[j] a).2.1 = a.2.1+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    simp [tableStep,ih.1,ih.2,Nat.add_assoc]

lemma tableStep_iterate_size {A B : Type} {ca : A → List Bool} {cb : B → List Bool}
    {f : A × ℕ → B} (p : Procedure (pairCode ca unaryCode) cb f)
    (n : ℕ) (a : A × (ℕ × List B)) (j : ℕ) (hj : j≤n) :
    (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (TimeBound.variable*(2*p.bound+4)).eval
        ((pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1) := by
  let N := (pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1
  let P := p.bound.eval N
  have hN : N = 2*n+2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+4 := by
    dsimp [N]
    simp only [pairCode_length,unaryCode_length,tableStateCode_length]
    omega
  have hb : ∀ j≤n, (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (tableStateCode ca cb a).length+j*(2*P+3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega)
      have hh := tableStep_iterate_fields f a j
      have hf : (cb (f (((tableStep f)^[j] a).1,((tableStep f)^[j] a).2.1))).length≤P := by
        refine (p.size _).trans (p.bound.monotone ?_)
        simp only [pairCode_length,unaryCode_length,hh.1,hh.2]
        omega
      rw [iterate_succ_apply']
      simp only [tableStateCode_length,tableStep,listCode_append,
        listCode_singleton,List.length_append,codeWord_length] at *
      linarith only [ih,hf]
  have hb' := hb j hj
  have hbase : (tableStateCode ca cb a).length≤N := by
    rw [tableStateCode_length,hN]; omega
  have hjN : j≤N := by omega
  change _ ≤ N*(2*P+4)
  linarith only [hb',hbase,Nat.mul_le_mul_right (2*P+3) hjN]

lemma tableStep_iterate_start {A B : Type} (f : A × ℕ → B) (a : A) (n : ℕ) :
    (tableStep f)^[n] (a,0,[]) = (a,n,(List.range n).map (fun i => f (a,i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [tableStep,List.range_succ]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

theorem tableStep (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (tableStateCode ca cb) (tableStateCode ca cb) (StackLanguage.tableStep f) := by
  have ha := fst ca (pairCode unaryCode (listCode cb))
  have hr := snd ca (pairCode unaryCode (listCode cb))
  have hi := (fst unaryCode (listCode cb)).comp hr
  have hl := (snd unaryCode (listCode cb)).comp hr
  have hv := hf.comp (ha.pair hi)
  exact (ha.pair ((unarySucc.comp hi).pair
    ((listAppend cb).comp (hl.pair ((listSingleton cb).comp hv))))).of_eq (by intro a; rfl)

theorem tabulate (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (pairCode unaryCode ca) (listCode cb)
      (fun a => (List.range a.1).map (fun i => f (a.2,i))) := by
  obtain ⟨p⟩ := hf
  have ht := tableStep (show Feasible (pairCode ca unaryCode) cb f from ⟨p⟩)
  have hi := ht.iterate (TimeBound.variable*(2*p.bound+4)) (tableStep_iterate_size p)
  have ha := snd unaryCode ca
  have hn := fst unaryCode ca
  have hinit := ha.pair ((const (pairCode unaryCode ca) unaryCode 0).pair
    (const (pairCode unaryCode ca) (listCode cb) []))
  have he := hi.comp (hn.pair hinit)
  have ho := ((snd unaryCode (listCode cb)).comp (snd ca (pairCode unaryCode (listCode cb)))).comp he
  exact ho.of_eq (by intro a; simp only [comp_apply,tableStep_iterate_start])

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem id : Poly (fun a : A => a) := Feasible.id code
@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

theorem subtypeMk {f : A → B} {P : B → Prop} (hf : Poly f) (h : ∀ a,P (f a)) :
    Poly (fun a => (⟨f a,h a⟩ : {b // P b})) :=
  hf.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem of_eq {f g : A → B} (hf : Poly f) (h : ∀ a,f a=g a) : Poly g :=
  Feasible.of_eq hf h

@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Poly c)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => if c a then f a else g a) :=
  Feasible.cond hc hf hg

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul

@[fun_prop] theorem unarySucc : Poly (fun a : Unary => Unary.mk (a.val+1)) :=
  Feasible.unarySucc.recode _ _ _ Unary.val (by intro a; rfl) (by intro a; rfl)
@[fun_prop] theorem unaryAdd : Poly (fun a : Unary×Unary => Unary.mk (a.1.val+a.2.val)) :=
  Feasible.unaryAdd.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

@[fun_prop] theorem listCons : Poly (fun a : A×List A => a.1::a.2) := Feasible.listCons code
@[fun_prop] theorem listSingleton : Poly (fun a : A => [a]) := Feasible.listSingleton code
@[fun_prop] theorem listAppend : Poly (fun a : List A×List A => a.1++a.2) := Feasible.listAppend code
@[fun_prop] theorem wordAppend : Poly (fun a : BitWord×BitWord => BitWord.mk (a.1.val++a.2.val)) :=
  Feasible.appendWord.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

theorem tabulate {f : A×Unary → B} (hf : Poly f) :
    Poly (fun a : Unary×A => (List.range a.1.val).map (fun i => f (a.2,⟨i⟩))) := by
  have h := hf.recode (pairCode (code : A→List Bool) unaryCode) code
    (fun a : A×ℕ => f (a.1,⟨a.2⟩)) (fun a => (a.1,Unary.mk a.2))
    (by intro a; rfl) (by intro a; rfl)
  exact h.tabulate.recode _ _ _ (fun a => (a.1.val,a.2)) (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A : Type} (ca : A → List Bool)

theorem listUncons (z : A) : Feasible (listCode ca) (pairCode ca (listCode ca))
    (fun a => (a.headD z,a.tail)) := by
  refine (show Feasible _root_.id _root_.id _ from ⟨Procedure.padEmpty (codeWord (ca z))⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => simp [pairCode]
  | cons b a =>
    have hne : codeWord (ca b)++listCode ca a≠[] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [pairCode,hne]

theorem listTail (z : A) : Feasible (listCode ca) (listCode ca) List.tail :=
  (snd ca (listCode ca)).comp (listUncons ca z)

theorem listHeadD (z : A) : Feasible (listCode ca) ca (fun a => a.headD z) :=
  (fst ca (listCode ca)).comp (listUncons ca z)

end Feasible

lemma listCode_tail_le {A : Type} (ca : A → List Bool) (a : List A) :
    (listCode ca a.tail).length≤(listCode ca a).length := by
  cases a <;> simp

lemma listCode_iterate_tail_le {A : Type} (ca : A → List Bool) (a : List A) (n : ℕ) :
    (listCode ca (List.tail^[n] a)).length≤(listCode ca a).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (listCode_tail_le ca _).trans ih

namespace Poly
variable {A : Type} [Coding A]

@[fun_prop] theorem listTail [Inhabited A] : Poly (List.tail : List A → List A) :=
  Feasible.listTail code default
@[fun_prop] theorem listHeadD (z : A) : Poly (fun a : List A => a.headD z) :=
  Feasible.listHeadD code z

theorem iterate {f : A → A} (hf : Poly f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (code (f^[i] a)).length≤Q.eval ((pairCode unaryCode code (n,a)).length+1)) :
    Poly (fun a : Unary×A => f^[a.1.val] a.2) :=
  (Feasible.iterate hf Q hQ).recode _ _ _ (fun a => (a.1.val,a.2))
    (by intro a; rfl) (by intro a; rfl)

theorem listDrop [Inhabited A] : Poly (fun a : Unary×List A => a.2.drop a.1.val) := by
  have hh := (listTail (A:=A)).iterate TimeBound.variable (by
    intro n a i hi
    have h := listCode_iterate_tail_le (code : A → List Bool) a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    change (listCode code (List.tail^[i] a)).length≤_ at ⊢
    change _≤2*n+1+(listCode code a).length+1
    omega)
  refine hh.of_eq ?_
  intro a
  exact List.tail_iterate _ _

theorem listGetD [Inhabited A] (z : A) :
    Poly (fun a : Unary×List A => (a.2.drop a.1.val).headD z) :=
  (listHeadD z).comp listDrop

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

@[fun_prop] theorem listLength {A : Type} [Coding A] : Poly (fun a : List A => Unary.mk a.length) :=
  (show Feasible (listCode code) unaryCode List.length from ⟨Procedure.listLength code⟩).recode
    _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Poly

@[fun_prop] theorem natDifference : Poly (fun a : ℕ×ℕ => (a.1:ℤ)-(a.2:ℤ)) := by
  have h := Feasible.pair natLt natDifferenceAbs
  refine h.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change pairCode boolCode Nat.bits (decide (a.1<a.2),_) = intCode _
  have hsign : decide (a.1<a.2)=decide ((a.1:ℤ)-(a.2:ℤ)<0) := by
    simp only [sub_neg, Int.ofNat_lt]
  simp only [intCode,hsign, id_eq]

@[fun_prop] theorem intSign : Poly (fun a : ℤ => decide (a<0)) :=
  (Feasible.fst boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem intAbs : Poly (Int.natAbs : ℤ → ℕ) :=
  (Feasible.snd boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

lemma int_decompose (z : ℤ) : (positivePart z : ℤ)-(negativePart z : ℤ)=z := by
  by_cases h : z<0
  · simp [positivePart,negativePart,h,abs_of_neg h]
  · simp [positivePart,negativePart,h,abs_of_nonneg (by omega : 0≤z)]

namespace Poly

@[fun_prop] theorem positivePart_poly : Poly StackLanguage.positivePart := by
  unfold StackLanguage.positivePart
  fun_prop
@[fun_prop] theorem negativePart_poly : Poly StackLanguage.negativePart := by
  unfold StackLanguage.negativePart
  fun_prop

@[fun_prop] theorem natCastInt : Poly (fun a : ℕ => (a : ℤ)) := by
  have h := natDifference.comp (show Poly (fun a : ℕ => (a,0)) by fun_prop)
  exact h.of_eq (by intro a;simp)
@[fun_prop] theorem intNeg : Poly (fun a : ℤ => -a) := by
  have h := natDifference.comp (show Poly (fun a : ℤ => (negativePart a,positivePart a)) by fun_prop)
  exact h.of_eq (by intro a; have hh := int_decompose a;omega)
@[fun_prop] theorem intAdd : Poly (fun a : ℤ×ℤ => a.1+a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1+positivePart a.2,negativePart a.1+negativePart a.2)) by fun_prop)
  exact h.of_eq (by intro a;push_cast; have h1 := int_decompose a.1;have h2 := int_decompose a.2;omega)
@[fun_prop] theorem intMul : Poly (fun a : ℤ×ℤ => a.1*a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1*positivePart a.2+negativePart a.1*negativePart a.2,
      positivePart a.1*negativePart a.2+negativePart a.1*positivePart a.2)) by fun_prop)
  refine h.of_eq ?_
  intro a
  push_cast
  conv_rhs => rw [← int_decompose a.1,← int_decompose a.2]
  ring

@[fun_prop] theorem natZero : Poly (fun a : ℕ => decide (a=0)) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) ?_
  intro a
  change boolCode a.bits.isEmpty = boolCode (decide (a=0))
  by_cases h : a=0
  · simp [h]
  · have hh : a.bits≠[] := by
      intro e
      have he := congrArg wordValue e
      simp only [wordValue_bits,wordValue] at he
      exact h he
    cases he : a.bits with
    | nil => exact (hh he).elim
    | cons b w => simp [show a≠0 from h]

@[fun_prop] theorem intZero : Poly (fun a : ℤ => decide (a=0)) := by
  have h := natZero.comp intAbs
  exact h.of_eq (by intro a;simp)

@[fun_prop] theorem boolNot : Poly Bool.not := by
  have h : Poly (fun a : Bool => if a then false else true) := by fun_prop
  exact h.of_eq (by intro a;cases a <;> rfl)
@[fun_prop] theorem boolAnd : Poly (fun a : Bool×Bool => a.1 && a.2) := by
  have h : Poly (fun a : Bool×Bool => if a.1 then a.2 else false) := by fun_prop
  exact h.of_eq (by intro a;cases a.1 <;> rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma succ_iterate (a n : ℕ) : Nat.succ^[n] a=a+n := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,Nat.add_assoc]

lemma bits_length_le (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

namespace Poly
@[fun_prop] theorem unaryToNat : Poly (Unary.val : Unary → ℕ) := by
  have hs : Poly Nat.succ := by
    exact (natAdd.comp (show Poly (fun a : ℕ => (a,1)) by fun_prop)).of_eq (by intro a;rfl)
  have hh := hs.iterate (2*TimeBound.variable) (by
    intro n a i hi
    simp only [succ_iterate,nat_code_length,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable,pairCode_length,unaryCode_length]
    have h := add_bits_length a i
    have h' := bits_length_le i
    omega)
  have ht := hh.comp (show Poly (fun a : Unary => (a,(0:ℕ))) by fun_prop)
  exact ht.of_eq (by intro a;simp [succ_iterate])

@[fun_prop] theorem unaryPred : Poly (fun a : Unary => Unary.mk (a.val-1)) :=
  (show Feasible unaryCode unaryCode Nat.pred from ⟨Procedure.unaryPred⟩).recode
    _ _ _ Unary.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem unaryZero : Poly (fun a : Unary => decide (a.val=0)) := by
  exact natZero.comp unaryToNat

@[fun_prop] theorem unaryLt : Poly (fun a : Unary×Unary => decide (a.1.val<a.2.val)) := by
  exact natLt.comp (show Poly (fun a : Unary×Unary => (a.1.val,a.2.val)) by fun_prop)

@[fun_prop] theorem unaryLe : Poly (fun a : Unary×Unary => decide (a.1.val≤a.2.val)) := by
  have hh := boolNot.comp (unaryLt.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  exact hh.of_eq (by
    intro a
    by_cases h : a.1.val≤a.2.val
    · simp [h,show ¬a.2.val<a.1.val by omega]
    · simp [h,show a.2.val<a.1.val by omega])

@[fun_prop] theorem unaryEq : Poly (fun a : Unary×Unary => decide (a.1.val=a.2.val)) := by
  have hh := boolAnd.comp (unaryLe.pair
    (unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)))
  exact hh.of_eq (by intro a;by_cases h : a.1.val=a.2.val <;> simp_all;omega)

lemma unaryPred_iterate (a : Unary) (n : ℕ) :
    (fun a : Unary => Unary.mk (a.val-1))^[n] a=Unary.mk (a.val-n) := by
  induction n with
  | zero => cases a;rfl
  | succ n ih => simp [iterate_succ_apply',ih,Nat.sub_sub ]

@[fun_prop] theorem unarySub : Poly (fun a : Unary×Unary => Unary.mk (a.1.val-a.2.val)) := by
  have hh := unaryPred.iterate TimeBound.variable (by
    intro n a i hi
    simp only [unaryPred_iterate,unary_code_length,TimeBound.eval_variable,pairCode_length,
      unaryCode_length]
    omega)
  have ht := hh.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  exact ht.of_eq (by intro a;exact unaryPred_iterate _ _)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma int_add_bits_le (a b : ℤ) : (a+b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length :=
  (nat_bits_mono (Int.natAbs_add_le a b)).trans (add_bits_length a.natAbs b.natAbs)

lemma int_mul_bits_le (a b : ℤ) : (a*b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length := by
  simpa only [Int.natAbs_mul, wordValue_bits] using product_bits_length a.natAbs.bits b.natAbs.bits

lemma powerStep_iterate (a : ℤ×ℤ) (n : ℕ) :
    (fun a : ℤ×ℤ => (a.1,a.2*a.1))^[n] a=(a.1,a.2*a.1^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,pow_succ,mul_assoc]

lemma int_pow_bits_le (a : ℤ) (n : ℕ) : (a^n).natAbs.bits.length≤1+n*a.natAbs.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := int_mul_bits_le (a^n) a
    linarith only [ih,hh]

namespace Poly

@[fun_prop] theorem intPow : Poly (fun a : ℤ×Unary => a.1^a.2.val) := by
  have hs : Poly (fun a : ℤ×ℤ => (a.1,a.2*a.1)) := by fun_prop
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [powerStep_iterate,prod_code_length,int_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hh := int_mul_bits_le a.2 (a.1^i)
    have hp := int_pow_bits_le a.1 i
    have hin := Nat.mul_le_mul_right a.1.natAbs.bits.length hi
    nlinarith only [hh,hp,hin,Nat.zero_le (a.1.natAbs.bits.length^2),
      Nat.zero_le (a.2.natAbs.bits.length^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : ℤ×Unary => (a.2,(a.1,(1:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [powerStep_iterate])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma sumStep_code_le (a : List ℤ×ℤ) : (code (sumStep a)).length≤(code a).length := by
  rcases a with ⟨l,z⟩
  cases l with
  | nil => simp [sumStep]
  | cons x l =>
    have hh := int_add_bits_le z x
    simp only [sumStep,List.tail_cons,List.headD_cons,prod_code_length,int_code_length]
    change 2*(listCode code l).length+1+(z+x).natAbs.bits.length+3≤
      2*(listCode code (x::l)).length+1+z.natAbs.bits.length+3
    simp only [listCode_cons,List.length_append,codeWord_length,int_code_length]
    omega

lemma sumStep_code_iterate_le (a : List ℤ×ℤ) (n : ℕ) :
    (code (sumStep^[n] a)).length≤(code a).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact (sumStep_code_le _).trans ih

lemma sumStep_iterate_length (l : List ℤ) (z : ℤ) :
    sumStep^[l.length] (l,z)=([],z+l.sum) := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp only [sumStep,List.tail_cons,List.headD_cons,ih,List.sum_cons]
    simp [add_assoc]

namespace Poly
@[fun_prop] theorem listSum : Poly (List.sum : List ℤ → ℤ) := by
  have hs : Poly sumStep := by unfold sumStep; fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := sumStep_code_iterate_le a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have hm := (show Poly (Prod.snd : List ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : List ℤ => (Unary.mk a.length,(a,(0:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [sumStep_iterate_length])

end Poly
end RationalHitting.StackLanguage

end OAI
end
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma unaryMulStep_iterate (a : Unary×Unary) (n : ℕ) :
    (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val)))^[n] a=
      (a.1,Unary.mk (a.2.val+n*a.1.val)) := by
  induction n with
  | zero => cases a; cases ‹Unary› ; simp
  | succ n ih => simp only [iterate_succ_apply',ih];congr 2;simp [Nat.succ_mul,Nat.add_assoc]

namespace Poly
@[fun_prop] theorem unaryMul : Poly (fun a : Unary×Unary => Unary.mk (a.1.val*a.2.val)) := by
  have hs : Poly (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val))) :=
    (show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
      (unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [unaryMulStep_iterate,prod_code_length,unary_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hin := Nat.mul_le_mul_right a.1.val hi
    nlinarith only [hin,Nat.zero_le (a.1.val^2),Nat.zero_le (a.2.val^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (ht.comp (show Poly (fun a : Unary×Unary => (a.2,(a.1,(⟨0⟩:Unary)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [unaryMulStep_iterate,Nat.mul_comm])

theorem unaryPow (k : ℕ) : Poly (fun a : Unary => Unary.mk (a.val^k)) := by
  induction k with
  | zero => simpa using (const (A:=Unary) (Unary.mk 1))
  | succ k ih =>
    exact (unaryMul.comp (ih.pair (show Poly (fun a : Unary => a) from id))).of_eq
      (by intro a;simp [pow_succ])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma divStep_size (a : DivState) : (code (divStep a)).length≤(code a).length+3 := by
  unfold divStep
  split_ifs <;> simp only [prod_code_length,unary_code_length] <;> omega

lemma divStep_iterate_size (a : DivState) (n : ℕ) :
    (code (divStep^[n] a)).length≤(code a).length+3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hh:=divStep_size (divStep^[n] a)
    omega

lemma divStep_expected (d n : ℕ) :
    divStep (⟨d⟩,(⟨n/d⟩,⟨n%d⟩))=(⟨d⟩,(⟨(n+1)/d⟩,⟨(n+1)%d⟩)) := by
  by_cases hd : d=0
  · subst d;simp [divStep]
  have hp : 0<d := by omega
  have hr := Nat.mod_lt n hp
  have he := Nat.div_add_mod n d
  by_cases h : d≤n%d+1
  · have hb : n%d+1=d := by omega
    have hn : n+1=d*(n/d+1) := by linarith only [he,hb]
    have hq : (n+1)/d=n/d+1 := Nat.div_eq_of_eq_mul_right hp hn
    have hm : (n+1)%d=0 := by rw [hn,Nat.mul_mod_right]
    simp [divStep,hp,hq,hm,hb]
  · have hb : n%d+1<d := by omega
    have hq : (n+1)/d=n/d := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using (show d*(n/d)≤n+1 by omega)) (by linarith only [he,hb])
    have hm : (n+1)%d=n%d+1 := by
      have hh := Nat.div_add_mod (n+1) d
      rw [hq] at hh
      omega
    simp [divStep,h,hq,hm]

lemma divStep_iterate (d : Unary) (n : ℕ) :
    divStep^[n] (d,(⟨0⟩,⟨0⟩))=(d,(⟨n/d.val⟩,⟨n%d.val⟩)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    exact divStep_expected d.val n

namespace Poly
@[fun_prop] theorem divStep_poly : Poly divStep := by
  have hc : Poly (fun a : DivState => decide (0<a.1.val ∧ a.1.val≤a.2.2.val+1)) := by
    have hz := boolNot.comp (unaryZero.comp (show Poly (Prod.fst : DivState → Unary) from fst))
    have hle := unaryLe.comp ((show Poly (Prod.fst : DivState → Unary) from fst).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)))
    exact (boolAnd.comp (hz.pair hle)).of_eq (by intro a;simp [Nat.pos_iff_ne_zero])
  have hy : Poly (fun a : DivState => ((⟨a.2.1.val+1⟩:Unary),(⟨a.2.2.val+1-a.1.val⟩:Unary))) :=
    (unarySucc.comp (show Poly (fun a : DivState => a.2.1) by fun_prop)).pair
      (unarySub.comp ((unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)).pair
        (show Poly (Prod.fst : DivState → Unary) from fst)))
  have hn : Poly (fun a : DivState => (a.2.1,(⟨a.2.2.val+1⟩:Unary))) :=
    (show Poly (fun a : DivState => a.2.1) by fun_prop).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop))
  exact ((show Poly (Prod.fst : DivState → Unary) from fst).pair (hc.cond hy hn)).of_eq
    (by intro a;simp [divStep])

@[fun_prop] theorem unaryDivMod : Poly (fun a : Unary×Unary => ((⟨a.1.val/a.2.val⟩:Unary),(⟨a.1.val%a.2.val⟩:Unary))) := by
  have hh := divStep_poly.iterate (4*TimeBound.variable) (by
    intro n a i hi
    have h:=divStep_iterate_size a i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : DivState → Unary×Unary) from snd).comp
    (hh.comp (show Poly (fun a : Unary×Unary => (a.1,(a.2,((⟨0⟩:Unary),(⟨0⟩:Unary))))) by fun_prop))
  exact ho.of_eq (by intro a;simp [divStep_iterate])

@[fun_prop] theorem unaryDiv : Poly (fun a : Unary×Unary => Unary.mk (a.1.val/a.2.val)) := fst.comp unaryDivMod
@[fun_prop] theorem unaryMod : Poly (fun a : Unary×Unary => Unary.mk (a.1.val%a.2.val)) := snd.comp unaryDivMod
end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

namespace Poly
@[fun_prop] theorem bitLength : Poly (fun a : BitWord => Unary.mk a.val.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ BitWord.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natBitLength : Poly (fun a : ℕ => Unary.mk a.bits.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natSize : Poly (fun a : ℕ => Unary.mk a.size) :=
  natBitLength.of_eq (fun a => congrArg Unary.mk (Nat.size_eq_bits_len a))
end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma doubleBelow_iterate_bound (t v k : ℕ) : (doubleBelow t)^[k] v≤ max v (2*t) := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [iterate_succ_apply']
    change (if (doubleBelow t)^[k] v≤t then (doubleBelow t)^[k] v+(doubleBelow t)^[k] v
      else (doubleBelow t)^[k] v)≤ max v (2*t)
    split_ifs with h
    · exact (show (doubleBelow t)^[k] v+(doubleBelow t)^[k] v≤2*t by omega).trans (le_max_right _ _)
    · exact ih

lemma doubleState_iterate (a : Unary×Unary) (k : ℕ) :
    doubleState^[k] a=(a.1,⟨(doubleBelow a.1.val)^[k] a.2.val⟩) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,doubleState]

lemma doubleBelow_iterate_pow (t k : ℕ) (hk : k≤t.size) :
    (doubleBelow t)^[k] 1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega)]
    have h : 2^k≤t := by
      by_contra hh
      have hs := Nat.size_le.mpr (show t<2^k by omega)
      omega
    simp [doubleBelow,h,pow_succ,Nat.mul_two]

lemma nat_size_log {t : ℕ} (ht : 0<t) : t.size=Nat.log 2 t+1 := by
  have hle := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) t)
  have hpow := Nat.pow_log_le_self 2 ht.ne'
  have hlo : Nat.log 2 t<t.size := by
    by_contra hh
    have h := Nat.size_le.mp (show t.size≤Nat.log 2 t by omega)
    omega
  omega

namespace Poly
@[fun_prop] theorem doubleState_poly : Poly doubleState := by
  have hc := unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  have hs := unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.2)) by fun_prop)
  exact ((show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
    (hc.cond hs (show Poly (Prod.snd : Unary×Unary → Unary) from snd))).of_eq
      (by intro a;simp [doubleState,doubleBelow];split_ifs <;> rfl)

@[fun_prop] theorem unaryNextPower : Poly (fun a : Unary => Unary.mk (2^a.val.size)) := by
  have hh := doubleState_poly.iterate (2*TimeBound.variable) (by
    intro n a i hi
    rw [doubleState_iterate]
    have hb := doubleBelow_iterate_bound a.1.val a.2.val i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,
      pairCode_length,unaryCode_length,prod_code_length,unary_code_length]
    omega)
  have hn := natSize.comp unaryToNat
  have hout := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (hh.comp (hn.pair (show Poly (fun a : Unary => (a,(⟨1⟩:Unary))) by fun_prop)))
  exact hout.of_eq (by intro a;simp [doubleState_iterate,doubleBelow_iterate_pow])

@[fun_prop] theorem unaryLogTwo : Poly (fun a : Unary => Unary.mk (Nat.log 2 a.val)) := by
  have hh := unaryPred.comp (natSize.comp unaryToNat)
  refine hh.of_eq ?_
  intro a
  by_cases h : a.val=0
  · simp [h]
  · simp [nat_size_log (show 0<a.val by omega)]

end Poly
end RationalHitting.StackLanguage

end OAI
end
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {A : Type} [Coding A]

 lemma flattenStep_code_le (a : List (List A)×List A) :
    (code (flattenStep a)).length≤(code a).length := by
  rcases a with ⟨l,r⟩
  cases l with
  | nil => simp [flattenStep]
  | cons x l =>
    simp only [flattenStep,List.tail_cons,List.headD_cons,prod_code_length]
    change 2*(listCode code l).length+1+(listCode code (r++x)).length≤
      2*(listCode code (x::l)).length+1+(listCode code r).length
    simp only [listCode_cons,listCode_append,List.length_append,codeWord_length]
    change _≤2*(2*(listCode code x).length+1+(listCode code l).length)+1+(listCode code r).length
    omega

 lemma flattenStep_iterate_code (a : List (List A)×List A) (k : ℕ) :
    (code (flattenStep^[k] a)).length≤(code a).length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact (flattenStep_code_le _).trans ih

 lemma flattenStep_iterate {A : Type} [Coding A] (l : List (List A)) (r : List A) :
    flattenStep^[l.length] (l,r)=([],r++l.flatten) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp [flattenStep,ih,List.append_assoc]

namespace Poly
@[fun_prop] theorem listFlatten : Poly (List.flatten : List (List A) → List A) := by
  have hs : Poly (flattenStep (A:=A)) := by
    unfold flattenStep
    fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := flattenStep_iterate_code a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : List (List A)×List A → List A) from snd).comp
    (ht.comp (show Poly (fun a : List (List A) => (Unary.mk a.length,(a,([] : List A)))) by fun_prop))
  exact ho.of_eq (by intro a;simp [flattenStep_iterate])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma concatStep_code_le (a : List BitWord×BitWord) :
    (code (concatStep a)).length≤(code a).length := by
  rcases a with ⟨l,⟨r⟩⟩
  cases l with
  | nil => simp [concatStep]
  | cons x l =>
    simp only [concatStep,List.tail_cons,List.headD_cons,prod_code_length]
    change 2*(listCode code l).length+1+(r++x.val).length≤
      2*(listCode code (x::l)).length+1+r.length
    simp only [listCode_cons,List.length_append,codeWord_length]
    change _≤2*(2*x.val.length+1+(listCode code l).length)+1+r.length
    omega

lemma concatStep_iterate_code (a : List BitWord×BitWord) (k : ℕ) :
    (code (concatStep^[k] a)).length≤(code a).length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact (concatStep_code_le _).trans ih

lemma concatStep_iterate (l : List BitWord) (r : List Bool) :
    concatStep^[l.length] (l,⟨r⟩)=([],⟨r++l.flatMap BitWord.val⟩) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp [concatStep,ih,List.append_assoc]

namespace Poly
@[fun_prop] theorem wordConcat : Poly (fun l : List BitWord => BitWord.mk (l.flatMap BitWord.val)) := by
  have hs : Poly concatStep := by
    have hh : Poly (fun a : List BitWord×BitWord => (a.2,a.1.headD ⟨[]⟩)) := by fun_prop
    exact (listTail.comp fst).pair (wordAppend.comp hh)
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := concatStep_iterate_code a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : List BitWord×BitWord → BitWord) from snd).comp
    (ht.comp (show Poly (fun a : List BitWord => (Unary.mk a.length,(a,(⟨[]⟩ : BitWord)))) by fun_prop))
  exact ho.of_eq (by intro a;simp [concatStep_iterate])
end Poly
end RationalHitting.StackLanguage

end OAI
end

section
set_option linter.all false
namespace OAI
namespace RationalHitting.StackLanguage
namespace Poly
variable {A B : Type} [Coding A] [Coding B]

theorem tabulateUp {n : A → ℕ} {f : A×Unary → B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).map (fun i => f (a,⟨i⟩))) :=
  hf.tabulate.comp (hn.pair (show Poly (fun a : A => a) from id))

theorem flatMapUp {n : A → ℕ} {f : A×Unary → List B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).flatMap (fun i => f (a,⟨i⟩))) :=
  (listFlatten.comp (tabulateUp hn hf)).of_eq (by intro a;rw [List.flatMap_def])

theorem wordRange {n : A → ℕ} {f : A×Unary → BitWord}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => BitWord.mk ((List.range (n a)).flatMap (fun i => (f (a,⟨i⟩)).val))) :=
  (wordConcat.comp (tabulateUp hn hf)).of_eq (by intro a;simp [List.flatMap_map])
end Poly
end RationalHitting.StackLanguage
end OAI
end


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

open Function

structure Exec {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) where
  Registers : Type
  finite : Fintype Registers
  decEq : DecidableEq Registers
  input : Registers
  output : Registers
  program : @Program Registers
  correct : ∀ a, ∃ t,
    @Eval Registers decEq program (@single Registers decEq input (ca a))
      (@single Registers decEq output (cb (f a))) t

attribute [instance] Exec.finite Exec.decEq

namespace Exec
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

def ofProcedure (p : Procedure ca cb f) : Exec ca cb f where
  Registers := p.Registers
  finite := p.finite
  decEq := p.decEq
  input := p.input
  output := p.output
  program := p.program
  correct a := by obtain ⟨t, -, h⟩ := p.correct a; exact ⟨t, h⟩

def comp (q : Exec cb cc g) (p : Exec ca cb f) : Exec ca cc (g ∘ f) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (p.program.rename Sum.inl)
    (.seq (move (Sum.inl p.output) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
      (q.program.rename (Sum.inr ∘ Sum.inl)))
  correct a := by
    obtain ⟨t, he⟩ := p.correct a
    obtain ⟨u, hq⟩ := q.correct (f a)
    exact ⟨_, Eval.seq (he.rename_single Sum.inl Sum.inl_injective)
        (Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
          (hq.rename_single (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)))⟩

def recode {A' B' : Type} (p : Exec ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a, ca (e a) = ca' a) (ho : ∀ a, cb (f (e a)) = cb' (f' a)) : Exec ca' cb' f' where
  Registers := p.Registers
  finite := p.finite
  decEq := p.decEq
  input := p.input
  output := p.output
  program := p.program
  correct a := by
    obtain ⟨t, he⟩ := p.correct (e a)
    rw [hi, ho] at he
    exact ⟨t, he⟩

def iterate {ca : A → List Bool} {f : A → A} (p : Procedure ca ca f) :
    Exec (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  let q := p.toPort
  exact {
    Registers := (q.Registers ⊕ Unit) ⊕ Unit
    finite := inferInstance
    decEq := inferInstance
    input := Sum.inl (Sum.inl q.input)
    output := Sum.inl (Sum.inl q.input)
    program := .seq (splitPair (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl q.input)) (Sum.inr ()))
      ((Procedure.iterateProgram q).rename Sum.inl)
    correct := fun a => by
      obtain ⟨t, -, he⟩ := Procedure.eval_iterateProgram q rfl a.1 a.2
        (((List.range (a.1 + 1)).map (fun i => (ca (f^[i] a.2)).length)).sum) (by
          intro i hi
          apply List.le_sum_of_mem
          rw [List.mem_map]
          exact ⟨i, List.mem_range.2 (by omega), rfl⟩)
      have hs := eval_splitPair (tmp := Sum.inr ())
        (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit) ≠ Sum.inl (Sum.inl q.input))
        (by simp) (by simp) (unaryCode a.1) (ca a.2)
      rw [both_comm (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit) ≠
        Sum.inl (Sum.inl q.input))] at hs
      exact ⟨_, Eval.seq hs (by
        simpa only [extend_both Sum.inl Sum.inl_injective,
          extend_single Sum.inl Sum.inl_injective] using
          he.rename (Sum.inl : (q.Registers ⊕ Unit) → (q.Registers ⊕ Unit) ⊕ Unit)
            Sum.inl_injective (fun _ => []))⟩ }

end Exec

namespace Exec
variable {A B C : Type} [Coding A] [Coding B] [Coding C]

noncomputable def ofPoly {f : A → B} (h : Poly f) : Exec (code : A → List Bool) (code : B → List Bool) f :=
  ofProcedure (Classical.choice h)

noncomputable def iterPoly {f : A → A} (h : Poly f) :
    Exec (code : Unary × A → List Bool) (code : A → List Bool) (fun a => f^[a.1.val] a.2) :=
  (iterate (Classical.choice h)).recode _ _ _ (fun a => (a.1.val, a.2)) (fun _ => rfl) (fun _ => rfl)

end Exec

theorem exec_to_fin {B : Type} {cb : B → List Bool} {F : List Bool → B}
    (e : Exec (fun x : List Bool => x) cb F) :
    ∃ (r : ℕ) (p : Program (Fin r)) (ki ko : Fin r), ∀ x : List Bool, ∃ t : ℕ,
      Eval p (single ki x) (single ko (cb (F x))) t := by
  let eq := Fintype.equivFin e.Registers
  refine ⟨_, e.program.rename eq, eq e.input, eq e.output, fun x => ?_⟩
  obtain ⟨t, h⟩ := e.correct x
  exact ⟨t, h.rename_single eq eq.injective⟩

end OAI.RationalHitting.StackLanguage


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

namespace L35
variable {X : Type} [Coding X]

@[fun_prop] theorem uadd {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => Unary.mk ((f x).val + (g x).val)) := Poly.unaryAdd.comp (hf.pair hg)
@[fun_prop] theorem umul {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => Unary.mk ((f x).val * (g x).val)) := Poly.unaryMul.comp (hf.pair hg)
@[fun_prop] theorem udiv {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => Unary.mk ((f x).val / (g x).val)) := Poly.unaryDiv.comp (hf.pair hg)
@[fun_prop] theorem umod {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => Unary.mk ((f x).val % (g x).val)) := Poly.unaryMod.comp (hf.pair hg)
@[fun_prop] theorem usucc {f : X → Unary} (hf : Poly f) :
    Poly (fun x => Unary.mk ((f x).val + 1)) := Poly.unarySucc.comp hf
@[fun_prop] theorem ulog {f : X → Unary} (hf : Poly f) :
    Poly (fun x => Unary.mk (Nat.log 2 (f x).val)) := Poly.unaryLogTwo.comp hf
@[fun_prop] theorem ueq {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide ((f x).val = (g x).val)) := Poly.unaryEq.comp (hf.pair hg)
@[fun_prop] theorem ult {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide ((f x).val < (g x).val)) := Poly.unaryLt.comp (hf.pair hg)
@[fun_prop] theorem ule {f g : X → Unary} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide ((f x).val ≤ (g x).val)) := Poly.unaryLe.comp (hf.pair hg)
@[fun_prop] theorem uval {f : X → Unary} (hf : Poly f) :
    Poly (fun x => (f x).val) := Poly.unaryToNat.comp hf
@[fun_prop] theorem band {f g : X → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.boolAnd.comp (hf.pair hg)
@[fun_prop] theorem bnot {f : X → Bool} (hf : Poly f) :
    Poly (fun x => !f x) := Poly.boolNot.comp hf
@[fun_prop] theorem bor {f g : X → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := by
  have : Poly (fun x => !(!f x && !g x)) := by fun_prop
  exact this.of_eq (by intro x; cases f x <;> cases g x <;> rfl)
@[fun_prop] theorem iadd {f g : X → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.intAdd.comp (hf.pair hg)
@[fun_prop] theorem ineg {f : X → ℤ} (hf : Poly f) :
    Poly (fun x => -f x) := Poly.intNeg.comp hf
@[fun_prop] theorem icast {f : X → ℕ} (hf : Poly f) :
    Poly (fun x => ((f x : ℕ) : ℤ)) := Poly.natCastInt.comp hf
@[fun_prop] theorem izero {f : X → ℤ} (hf : Poly f) :
    Poly (fun x => decide (f x = 0)) := Poly.intZero.comp hf
@[fun_prop] theorem isum {f : X → List ℤ} (hf : Poly f) :
    Poly (fun x => (f x).sum) := Poly.listSum.comp hf
@[fun_prop] theorem llen {A : Type} [Coding A] {f : X → List A} (hf : Poly f) :
    Poly (fun x => Unary.mk (f x).length) := Poly.listLength.comp hf
@[fun_prop] theorem lappend {A : Type} [Coding A] {f g : X → List A} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.listAppend.comp (hf.pair hg)
@[fun_prop] theorem lsingle {A : Type} [Coding A] {f : X → A} (hf : Poly f) :
    Poly (fun x => [f x]) := Poly.listSingleton.comp hf
@[fun_prop] theorem wappend {f g : X → BitWord} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => BitWord.mk ((f x).val ++ (g x).val)) := Poly.wordAppend.comp (hf.pair hg)

lemma getD_eq_drop_headD {A : Type} (l : List A) (i : ℕ) (d : A) :
    l.getD i d = (l.drop i).headD d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp [ih]

@[fun_prop] theorem lgetD {A : Type} [Coding A] [Inhabited A] (d : A) {f : X → List A} {g : X → Unary}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).getD (g x).val d) :=
  ((Poly.listGetD d).comp (hg.pair hf)).of_eq (by intro x; simp [getD_eq_drop_headD])

theorem tab {n : X → ℕ} {B : Type} [Coding B] {f : X × Unary → B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).map (fun i => f (a, ⟨i⟩))) := Poly.tabulateUp hn hf

theorem lmap {A B : Type} [Coding A] [Coding B] [Inhabited A] {g : A → B} (hg : Poly g) :
    Poly (List.map g) := by
  have h : Poly (fun l : List A => (List.range l.length).map
      (fun i => g (((l, (⟨i⟩ : Unary)) : List A × Unary).1.getD
        ((l, (⟨i⟩ : Unary)) : List A × Unary).2.val default))) := by
    apply tab (n := fun l : List A => l.length) (f := fun p : List A × Unary => g (p.1.getD p.2.val default))
    · fun_prop
    · exact hg.comp (lgetD default (by fun_prop) (by fun_prop))
  refine h.of_eq ?_
  intro l
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

lemma all_eq_sum (l : List Bool) :
    l.all id = decide ((l.map (fun b => if b then (0 : ℤ) else 1)).sum = 0) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b
    · have : 0 ≤ (l.map (fun b => if b then (0 : ℤ) else 1)).sum := by
        apply List.sum_nonneg; intro x hx; simp only [List.mem_map] at hx
        obtain ⟨a, -, rfl⟩ := hx; cases a <;> norm_num
      simp only [List.all_cons, id_eq, Bool.false_and, List.map_cons, List.sum_cons]
      symm; rw [decide_eq_false_iff_not]
      simp only [Bool.false_eq_true, if_false]
      omega
    · simp [ih]

@[fun_prop] theorem lall {f : X → List Bool} (hf : Poly f) : Poly (fun x => (f x).all id) := by
  have hm : Poly (List.map (fun b : Bool => if b then (0 : ℤ) else 1)) := lmap (by fun_prop)
  have : Poly (fun x => decide (((f x).map (fun b => if b then (0 : ℤ) else 1)).sum = 0)) :=
    izero (isum (hm.comp hf))
  exact this.of_eq (by intro x; rw [all_eq_sum])

@[fun_prop] theorem lany {f : X → List Bool} (hf : Poly f) : Poly (fun x => (f x).any id) := by
  have hm : Poly (List.map Bool.not) := lmap Poly.boolNot
  have : Poly (fun x => !(((f x).map Bool.not).all id)) := bnot (lall (hm.comp hf))
  refine this.of_eq ?_
  intro x
  induction (f x) with
  | nil => simp
  | cons b l ih => cases b <;> simp_all

end L35
end OAI.RationalHitting.StackLanguage


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

namespace L35
open SignFreeOracle.Separation.ExplicitBase
variable {X : Type} [Coding X]

lemma bne_nat (u v : ℕ) : (u != v) = !decide (u = v) := by
  by_cases h : u = v <;> simp [h]

lemma beq_nat (u v : ℕ) : (u == v) = decide (u = v) := by
  by_cases h : u = v <;> simp [h]

@[fun_prop] theorem adjBP {fN : X → Unary} {ft : X → List Bool} {fu fv : X → Unary}
    (hN : Poly fN) (ht : Poly ft) (hu : Poly fu) (hv : Poly fv) :
    Poly (fun x => adjB (fN x).val (ft x) (fu x).val (fv x).val) := by
  have : Poly (fun x => !decide ((fu x).val = (fv x).val) &&
      ((ft x).getD (Unary.mk ((fu x).val * (fN x).val + (fv x).val)).val false ||
       (ft x).getD (Unary.mk ((fv x).val * (fN x).val + (fu x).val)).val false)) := by
    fun_prop
  exact this.of_eq (by intro x; simp only [adjB, bne_nat])

@[fun_prop] theorem adjEP {fN : X → Unary} {ft : X → List Bool} {fa fb fx fy : X → Unary}
    (hN : Poly fN) (ht : Poly ft) (ha : Poly fa) (hb : Poly fb) (hx : Poly fx) (hy : Poly fy) :
    Poly (fun x => adjE (fN x).val (ft x) (fa x).val (fb x).val (fx x).val (fy x).val) := by
  have : Poly (fun x => adjB (fN x).val (ft x) (fx x).val (fy x).val &&
      !((decide ((fx x).val = (fa x).val) && decide ((fy x).val = (fb x).val)) ||
        (decide ((fx x).val = (fb x).val) && decide ((fy x).val = (fa x).val)))) := by
    fun_prop
  exact this.of_eq (by intro x; simp only [adjE, beq_nat])

end L35
end OAI.RationalHitting.StackLanguage


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

namespace L35
open SignFreeOracle.Separation.ExplicitBase
variable {X : Type} [Coding X]

@[fun_prop] theorem umk {f : X → Unary} (hf : Poly f) : Poly (fun x => Unary.mk (f x).val) :=
  hf.of_eq (fun _ => rfl)

lemma length_filter_eq_sum (l : List ℕ) (p : ℕ → Bool) :
    ((l.filter p).length : ℤ) = (l.map (fun v => if p v then (1 : ℤ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih] <;> ring

lemma dec_int_eq (a b : ℕ) : decide ((a : ℤ) + -(b : ℤ) = 0) = decide (a = b) :=
  decide_eq_decide.2 (by omega)

@[fun_prop] theorem regularP {fn fN : X → Unary} {ft : X → List Bool}
    (hn : Poly fn) (hN : Poly fN) (ht : Poly ft) :
    Poly (fun x => regularB (fn x).val (fN x).val (ft x)) := by
  have h2 : Poly (fun q : (X × Unary) × Unary =>
      if adjB (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val then (1 : ℤ) else 0) := by fun_prop
  have h1 : Poly (fun p : X × Unary =>
      decide (((List.range (fN p.1).val).map (fun i =>
        (fun q : (X × Unary) × Unary =>
          if adjB (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val then (1 : ℤ) else 0) (p, ⟨i⟩))).sum
        + -(((fn p.1).val : ℕ) : ℤ) = 0)) := by
    have := tab (n := fun p : X × Unary => (fN p.1).val) (by fun_prop) h2
    fun_prop
  have h0 := lall (tab (n := fun x => (fN x).val) (by fun_prop) h1)
  refine h0.of_eq ?_
  intro x
  rw [regularB, List.all_map]
  congr 1
  funext u
  simp only [Function.comp, id_eq]
  rw [← length_filter_eq_sum]
  simp only [degB, beq_nat]
  exact dec_int_eq _ _

@[fun_prop] theorem reachStepP {fN : X → Unary} {ft : X → List Bool} {fa fb : X → Unary}
    {fR : X → List Bool} (hN : Poly fN) (ht : Poly ft) (ha : Poly fa) (hb : Poly fb) (hR : Poly fR) :
    Poly (fun x => reachStep (fN x).val (ft x) (fa x).val (fb x).val (fR x)) := by
  have h2 : Poly (fun q : (X × Unary) × Unary =>
      (fR q.1.1).getD q.2.val false &&
        adjE (fN q.1.1).val (ft q.1.1) (fa q.1.1).val (fb q.1.1).val q.2.val q.1.2.val) := by
    fun_prop
  have h1 : Poly (fun p : X × Unary =>
      (fR p.1).getD p.2.val false ||
        ((List.range (fN p.1).val).map (fun i =>
          (fun q : (X × Unary) × Unary =>
            (fR q.1.1).getD q.2.val false &&
              adjE (fN q.1.1).val (ft q.1.1) (fa q.1.1).val (fb q.1.1).val q.2.val q.1.2.val)
            (p, ⟨i⟩))).any id) := by
    have := tab (n := fun p : X × Unary => (fN p.1).val) (by fun_prop) h2
    fun_prop
  have h0 := tab (n := fun x => (fN x).val) (by fun_prop) h1
  refine h0.of_eq ?_
  intro x
  rw [reachStep]
  congr 1
  funext y
  simp only [List.any_map]
  rfl

lemma code_listBool_length (l : List Bool) : (code l).length = 3 * l.length := by
  change (listCode boolCode l).length = _
  induction l with
  | nil => simp
  | cons a l ih => simp [listCode_cons, codeWord_length, ih, boolCode]; ring

def rstep (s : (Unary × (List Bool × (Unary × Unary))) × List Bool) :
    (Unary × (List Bool × (Unary × Unary))) × List Bool :=
  (s.1, reachStep s.1.1.val s.1.2.1 s.1.2.2.1.val s.1.2.2.2.val s.2)

theorem rstep_poly : Poly rstep := by
  unfold rstep; fun_prop

lemma rstep_iter (k : ℕ) (P : Unary × (List Bool × (Unary × Unary))) (R : List Bool) :
    rstep^[k] (P, R) = (P, (reachStep P.1.val P.2.1 P.2.2.1.val P.2.2.2.val)^[k] R) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

lemma reachStep_length (N : ℕ) (t : List Bool) (a b : ℕ) (R : List Bool) :
    (reachStep N t a b R).length = N := by simp [reachStep]

theorem rstep_iter_poly : Poly (fun p : Unary × ((Unary × (List Bool × (Unary × Unary))) × List Bool) =>
    rstep^[p.1.val] p.2) := by
  refine rstep_poly.iterate (5 * TimeBound.variable) ?_
  intro n s i _
  obtain ⟨P, R⟩ := s
  rw [rstep_iter]
  have hP : 2 * P.1.val + 1 ≤ (code P).length := by
    change 2 * P.1.val + 1 ≤ (pairCode code code P).length
    rw [pairCode_length]
    have : (code P.1).length = P.1.val := unaryCode_length _
    omega
  have hR' : (code ((reachStep P.1.val P.2.1 P.2.2.1.val P.2.2.2.val)^[i] R)).length ≤
      (code R).length + 3 * P.1.val := by
    cases i with
    | zero => simp
    | succ i =>
      rw [Function.iterate_succ_apply', code_listBool_length, reachStep_length]; omega
  change (pairCode code code (P, _)).length ≤ _
  simp only [pairCode_length, TimeBound.eval_mul, TimeBound.eval_numeral, TimeBound.eval_variable]
  have hPR : (code (P, R)).length = 2 * (code P).length + 1 + (code R).length :=
    pairCode_length _ _ _
  rw [hPR]
  omega

@[fun_prop] theorem reachSetP {fN : X → Unary} {ft : X → List Bool} {fa fb fu fk : X → Unary}
    (hN : Poly fN) (ht : Poly ft) (ha : Poly fa) (hb : Poly fb) (hu : Poly fu) (hk : Poly fk) :
    Poly (fun x => reachSet (fN x).val (ft x) (fa x).val (fb x).val (fu x).val (fk x).val) := by
  have hi : Poly (fun x => (List.range (fN x).val).map (fun i =>
      (fun q : X × Unary => decide (q.2.val = (fu q.1).val)) (x, ⟨i⟩))) :=
    tab (n := fun x => (fN x).val) (f := fun q : X × Unary => decide (q.2.val = (fu q.1).val))
      (by fun_prop) (by fun_prop)
  have h := rstep_iter_poly.comp (show Poly (fun x => (fk x, ((fN x, (ft x, (fa x, fb x))),
      (List.range (fN x).val).map (fun i =>
        (fun q : X × Unary => decide (q.2.val = (fu q.1).val)) (x, ⟨i⟩))))) by fun_prop)
  have h2 := Poly.snd.comp h
  refine h2.of_eq ?_
  intro x
  simp only [rstep_iter, reachSet, beq_nat]

@[fun_prop] theorem connectedP {fN : X → Unary} {ft : X → List Bool} (hN : Poly fN) (ht : Poly ft) :
    Poly (fun x => connectedB (fN x).val (ft x)) := by
  have h1 : Poly (fun q : X × Unary =>
      (reachSet (fN q.1).val (ft q.1) (fN q.1).val (fN q.1).val (Unary.mk 0).val (fN q.1).val).getD
        q.2.val false) := by fun_prop
  have h0 := lall (tab (n := fun x => (fN x).val) (by fun_prop) h1)
  refine h0.of_eq ?_
  intro x
  rw [connectedB, List.all_map]
  rfl

@[fun_prop] theorem girthP {fN fg : X → Unary} {ft : X → List Bool}
    (hN : Poly fN) (hg : Poly fg) (ht : Poly ft) :
    Poly (fun x => girthB (fN x).val (fg x).val (ft x)) := by
  have h2 : Poly (fun q : (X × Unary) × Unary =>
      !adjB (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val ||
        !(reachSet (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val q.1.2.val
          (Unary.mk ((fg q.1.1).val - (Unary.mk 2).val)).val).getD q.2.val false) := by
    have hs : Poly (fun q : (X × Unary) × Unary => Unary.mk ((fg q.1.1).val - (Unary.mk 2).val)) :=
      Poly.unarySub.comp (show Poly (fun q : (X × Unary) × Unary => (fg q.1.1, Unary.mk 2)) by fun_prop)
    have hr : Poly (fun q : (X × Unary) × Unary =>
        reachSet (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val q.1.2.val
          (Unary.mk ((fg q.1.1).val - (Unary.mk 2).val)).val) :=
      reachSetP (X := (X × Unary) × Unary) (fN := fun q => fN q.1.1) (ft := fun q => ft q.1.1)
        (fa := fun q => q.1.2) (fb := fun q => q.2) (fu := fun q => q.1.2)
        (fk := fun q => Unary.mk ((fg q.1.1).val - (Unary.mk 2).val))
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hs
    have ha : Poly (fun q : (X × Unary) × Unary => adjB (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val) :=
      adjBP (X := (X × Unary) × Unary) (fN := fun q => fN q.1.1) (ft := fun q => ft q.1.1) (fu := fun q => q.1.2)
        (fv := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    exact bor (bnot ha) (bnot (lgetD (X := (X × Unary) × Unary) false hr (g := fun q => q.2) (by fun_prop)))
  have h1 : Poly (fun p : X × Unary =>
      ((List.range (fN p.1).val).map (fun i =>
        (fun q : (X × Unary) × Unary =>
          !adjB (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val ||
            !(reachSet (fN q.1.1).val (ft q.1.1) q.1.2.val q.2.val q.1.2.val
              (Unary.mk ((fg q.1.1).val - (Unary.mk 2).val)).val).getD q.2.val false) (p, ⟨i⟩))).all id) :=
    lall (tab (n := fun p : X × Unary => (fN p.1).val) (by fun_prop) h2)
  have h0 := lall (tab (n := fun x => (fN x).val) (by fun_prop) h1)
  refine h0.of_eq ?_
  intro x
  rw [girthB, List.all_map]
  congr 1
  funext u
  simp only [Function.comp, id_eq, List.all_map]
  rfl

@[fun_prop] theorem checkP {fn fN fg : X → Unary} {ft : X → List Bool}
    (hn : Poly fn) (hN : Poly fN) (hg : Poly fg) (ht : Poly ft) :
    Poly (fun x => checkB (fn x).val (fN x).val (fg x).val (ft x)) := by
  unfold checkB; fun_prop

end L35
end OAI.RationalHitting.StackLanguage


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

namespace L35
open SignFreeOracle.Separation.ExplicitBase
variable {X : Type} [Coding X]

def hstep (s : Unary × List Bool) : Unary × List Bool :=
  (Unary.mk (s.1.val / (Unary.mk 2).val), s.2 ++ [decide (s.1.val % (Unary.mk 2).val = (Unary.mk 1).val)])

theorem hstep_poly : Poly hstep := by
  have h1 : Poly (fun s : Unary × List Bool => Unary.mk (s.1.val / (Unary.mk 2).val)) :=
    udiv (f := fun s : Unary × List Bool => s.1) (g := fun _ => Unary.mk 2) Poly.fst (Poly.const _)
  have h3 : Poly (fun s : Unary × List Bool => decide (s.1.val % (Unary.mk 2).val = (Unary.mk 1).val)) :=
    ueq (f := fun s : Unary × List Bool => Unary.mk (s.1.val % (Unary.mk 2).val)) (g := fun _ => Unary.mk 1)
      (umod (f := fun s : Unary × List Bool => s.1) (g := fun _ => Unary.mk 2) Poly.fst (Poly.const _))
      (Poly.const _)
  have h2 : Poly (fun s : Unary × List Bool =>
      s.2 ++ [decide (s.1.val % (Unary.mk 2).val = (Unary.mk 1).val)]) :=
    lappend (f := fun s : Unary × List Bool => s.2) Poly.snd (lsingle h3)
  exact h1.pair h2

lemma tableOf_succ (i c : ℕ) : tableOf (i + 1) c = tableOf i c ++ [c.testBit i] := by
  simp [tableOf, List.range_succ]

lemma hstep_iter (i c : ℕ) (acc : List Bool) :
    hstep^[i] (Unary.mk c, acc) = (Unary.mk (c / 2 ^ i), acc ++ tableOf i c) := by
  induction i with
  | zero => simp [tableOf]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, tableOf_succ, Nat.testBit_eq_decide_div_mod_eq]
    simp only [hstep, List.append_assoc]
    congr 2
    rw [Nat.div_div_eq_div_mul, pow_succ]

theorem hstep_iter_poly : Poly (fun p : Unary × (Unary × List Bool) => hstep^[p.1.val] p.2) := by
  refine hstep_poly.iterate (3 * TimeBound.variable + 3) ?_
  intro n s i hi
  obtain ⟨⟨c⟩, acc⟩ := s
  rw [hstep_iter]
  have e1 : ∀ (u : Unary) (l : List Bool), (code (u, l)).length = 2 * u.val + 1 + 3 * l.length := by
    intro u l
    change (pairCode code code (u, l)).length = _
    rw [pairCode_length, code_listBool_length]
    change 2 * (unaryCode u.val).length + 1 + _ = _
    rw [unaryCode_length]
  have e2 : (pairCode unaryCode code (n, ((⟨c⟩ : Unary), acc))).length =
      2 * n + 1 + (2 * c + 1 + 3 * acc.length) := by
    rw [pairCode_length, unaryCode_length, e1]
  rw [e1, e2]
  simp only [TimeBound.eval_add, TimeBound.eval_mul, TimeBound.eval_numeral, TimeBound.eval_variable,
    List.length_append]
  have : c / 2 ^ i ≤ c := Nat.div_le_self _ _
  have : (tableOf i c).length = i := by simp [tableOf]
  omega

@[fun_prop] theorem tableP {fL fc : X → Unary} (hL : Poly fL) (hc : Poly fc) :
    Poly (fun x => tableOf (fL x).val (fc x).val) := by
  have h := Poly.snd.comp (hstep_iter_poly.comp
    (show Poly (fun x => (fL x, (Unary.mk (fc x).val, ([] : List Bool)))) by fun_prop))
  refine h.of_eq ?_
  intro x
  simp only [hstep_iter, List.nil_append]

abbrev SState := (Unary × (Unary × Unary)) × (Unary × Bool)

def sstep (s : SState) : SState :=
  if s.2.2 then s
  else if checkB s.1.1.val s.1.2.1.val s.1.2.2.val
      (tableOf (Unary.mk (s.1.2.1.val * s.1.2.1.val)).val s.2.1.val) then (s.1, (s.2.1, true))
  else (s.1, (Unary.mk (s.2.1.val + 1), false))

theorem sstep_poly : Poly sstep := by
  have ht : Poly (fun s : SState => tableOf (Unary.mk (s.1.2.1.val * s.1.2.1.val)).val s.2.1.val) :=
    tableP (fL := fun s : SState => Unary.mk (s.1.2.1.val * s.1.2.1.val)) (fc := fun s : SState => s.2.1)
      (umul (f := fun s : SState => s.1.2.1) (g := fun s : SState => s.1.2.1) (by fun_prop) (by fun_prop))
      (by fun_prop)
  have hc : Poly (fun s : SState => checkB s.1.1.val s.1.2.1.val s.1.2.2.val
      (tableOf (Unary.mk (s.1.2.1.val * s.1.2.1.val)).val s.2.1.val)) :=
    checkP (fn := fun s : SState => s.1.1) (fN := fun s : SState => s.1.2.1) (fg := fun s : SState => s.1.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) ht
  have hA : Poly (fun s : SState => (s.1, (s.2.1, true))) := by fun_prop
  have hB : Poly (fun s : SState => (s.1, (Unary.mk (s.2.1.val + 1), false))) :=
    Poly.fst.pair ((usucc (f := fun s : SState => s.2.1) (by fun_prop)).pair (Poly.const _))
  have hf : Poly (fun s : SState => s.2.2) := by fun_prop
  exact Poly.cond hf Poly.id (Poly.cond hc hA hB)

lemma sstep_iter (k : ℕ) (P : Unary × (Unary × Unary)) (c : ℕ) (f : Bool) :
    sstep^[k] (P, (Unary.mk c, f)) =
      (P, (Unary.mk ((searchStep P.1.val P.2.1.val P.2.2.val)^[k] (c, f)).1,
        ((searchStep P.1.val P.2.1.val P.2.2.val)^[k] (c, f)).2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    generalize (searchStep P.1.val P.2.1.val P.2.2.val)^[k] (c, f) = q
    obtain ⟨c', f'⟩ := q
    cases f'
    · unfold sstep searchStep
      dsimp only
      by_cases hc : checkB P.1.val P.2.1.val P.2.2.val (tableOf (P.2.1.val * P.2.1.val) c') = true
      · rw [if_neg (by simp), if_pos hc, if_neg (by simp), if_pos hc]
      · rw [if_neg (by simp), if_neg hc, if_neg (by simp), if_neg hc]
    · unfold sstep searchStep
      rw [if_pos rfl, if_pos rfl]

end L35
end OAI.RationalHitting.StackLanguage


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

namespace L35
open SignFreeOracle.Separation.ExplicitBase

theorem repP : Poly (fun u : Unary => BitWord.mk (List.replicate u.val true)) :=
  (Feasible.id (code : Unary → List Bool)).recode code code _ _root_.id (fun _ => rfl) (fun _ => rfl)

theorem bitP : Poly (fun b : Bool => BitWord.mk [b]) :=
  (Feasible.id (code : Bool → List Bool)).recode code code _ _root_.id (fun _ => rfl) (fun _ => rfl)

def outF (s : SState) : BitWord :=
  BitWord.mk (List.replicate s.1.2.1.val true ++ [false] ++
    (List.range s.1.2.1.val).flatMap (fun u => (List.range s.1.2.1.val).map (fun v =>
      adjB s.1.2.1.val (tableOf (Unary.mk (s.1.2.1.val * s.1.2.1.val)).val s.2.1.val) u v)))

theorem outF_poly : Poly outF := by
  have ht : Poly (fun q : (SState × Unary) × Unary =>
      tableOf (Unary.mk (q.1.1.1.2.1.val * q.1.1.1.2.1.val)).val q.1.1.2.1.val) :=
    tableP (fL := fun q : (SState × Unary) × Unary => Unary.mk (q.1.1.1.2.1.val * q.1.1.1.2.1.val))
      (fc := fun q => q.1.1.2.1)
      (umul (f := fun q : (SState × Unary) × Unary => q.1.1.1.2.1) (g := fun q => q.1.1.1.2.1)
        (by fun_prop) (by fun_prop)) (by fun_prop)
  have ha : Poly (fun q : (SState × Unary) × Unary => BitWord.mk [adjB q.1.1.1.2.1.val
      (tableOf (Unary.mk (q.1.1.1.2.1.val * q.1.1.1.2.1.val)).val q.1.1.2.1.val) q.1.2.val q.2.val]) :=
    bitP.comp (adjBP (X := (SState × Unary) × Unary) (fN := fun q => q.1.1.1.2.1)
      (fu := fun q => q.1.2) (fv := fun q => q.2) (by fun_prop) ht (by fun_prop) (by fun_prop))
  have hin := Poly.wordRange (A := SState × Unary) (n := fun p => p.1.1.2.1.val) (by fun_prop) ha
  have hout := Poly.wordRange (A := SState) (n := fun s => s.1.2.1.val) (by fun_prop) hin
  have hr : Poly (fun s : SState => BitWord.mk (List.replicate s.1.2.1.val true)) :=
    repP.comp (by fun_prop)
  have h := wappend (wappend hr (Poly.const (BitWord.mk [false]))) hout
  refine h.of_eq ?_
  intro s
  simp only [outF, List.append_assoc]
  congr 2
  rw [List.flatMap_def, List.flatMap_def]
  congr 2
  apply List.map_congr_left
  intro u _
  exact List.map_eq_flatMap.symm

def initF (x : BitWord) : Unary × (Unary × Unary) :=
  (Unary.mk ((Unary.mk x.val.length).val * (Unary.mk x.val.length).val * (Unary.mk x.val.length).val *
    ((Unary.mk (Nat.log 2 (Unary.mk x.val.length).val + 1)).val *
     (Unary.mk (Nat.log 2 (Unary.mk x.val.length).val + 1)).val)),
   (Unary.mk 1, Unary.mk x.val.length))

theorem initF_poly : Poly initF := by
  unfold initF
  have hn : Poly (fun x : BitWord => Unary.mk x.val.length) := Poly.bitLength
  have hl : Poly (fun x : BitWord => Unary.mk (Nat.log 2 (Unary.mk x.val.length).val + 1)) :=
    usucc (ulog hn)
  exact (umul (umul (umul hn hn) hn) (umul hl hl)).pair ((Poly.const _).pair hn)

def dblF {A : Type} (p : Unary × A) : Unary × A := (Unary.mk (p.1.val + p.1.val), p.2)

theorem dblF_poly {A : Type} [Coding A] : Poly (dblF (A := A)) :=
  (uadd (f := fun p : Unary × A => p.1) (g := fun p : Unary × A => p.1) Poly.fst Poly.fst).pair Poly.snd

lemma dblF_iter {A : Type} (k c : ℕ) (a : A) :
    (dblF)^[k] (Unary.mk c, a) = (Unary.mk (2 ^ k * c), a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp only [dblF]; congr 2; ring

def sqStep (p : Unary × Unary) : Unary × Unary :=
  (p.1, if decide ((Unary.mk ((Unary.mk (p.2.val + 1)).val * (Unary.mk (p.2.val + 1)).val)).val ≤ p.1.val)
    then Unary.mk (p.2.val + 1) else p.2)

theorem sqStep_poly : Poly sqStep := by
  unfold sqStep
  have h1 : Poly (fun p : Unary × Unary => Unary.mk (p.2.val + 1)) := usucc Poly.snd
  have h2 : Poly (fun p : Unary × Unary =>
      decide ((Unary.mk ((Unary.mk (p.2.val + 1)).val * (Unary.mk (p.2.val + 1)).val)).val ≤ p.1.val)) :=
    ule (umul h1 h1) Poly.fst
  exact Poly.fst.pair (Poly.cond h2 h1 Poly.snd)

lemma sqStep_iter (k n : ℕ) : sqStep^[k] (Unary.mk n, Unary.mk 0) = (Unary.mk n, Unary.mk (min k (Nat.sqrt n))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [sqStep]
    by_cases hk : k < Nat.sqrt n
    · have : (k + 1) * (k + 1) ≤ n := Nat.le_sqrt.1 (by omega)
      rw [min_eq_left hk.le]
      rw [if_pos (by simpa using this)]
      congr 2; omega
    · have : ¬ (min k (Nat.sqrt n) + 1) * (min k (Nat.sqrt n) + 1) ≤ n := by
        intro h; have := Nat.le_sqrt.2 h; omega
      rw [if_neg (by simpa using this)]
      congr 2; omega

theorem sqrtP : Poly (fun u : Unary => Unary.mk (Nat.sqrt u.val)) := by
  have hit : Poly (fun p : Unary × (Unary × Unary) => sqStep^[p.1.val] p.2) := by
    refine sqStep_poly.iterate (3 * TimeBound.variable) ?_
    intro n s i _
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := s
    have hb : ∀ j, (sqStep^[j] ((⟨a⟩ : Unary), (⟨b⟩ : Unary))).1 = ⟨a⟩ ∧
        (sqStep^[j] ((⟨a⟩ : Unary), (⟨b⟩ : Unary))).2.val ≤ max a b := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, h2⟩ := ih
        generalize sqStep^[j] ((⟨a⟩ : Unary), (⟨b⟩ : Unary)) = q at h1 h2
        obtain ⟨q1, q2⟩ := q
        simp only at h1; subst h1
        simp only [sqStep]
        refine ⟨by simp, ?_⟩
        split
        · rename_i h; simp only [decide_eq_true_eq] at h
          have : q2.val + 1 ≤ (q2.val + 1) * (q2.val + 1) := Nat.le_mul_self _
          simp only; omega
        · exact h2
    obtain ⟨h1, h2⟩ := hb i
    have e : ∀ u v : Unary, (code (u, v)).length = 2 * u.val + 1 + v.val := by
      intro u v
      change (pairCode code code (u, v)).length = _
      rw [pairCode_length]
      change 2 * (unaryCode u.val).length + 1 + (unaryCode v.val).length = _
      rw [unaryCode_length, unaryCode_length]
    rw [show sqStep^[i] ((⟨a⟩ : Unary), (⟨b⟩ : Unary)) =
      ((sqStep^[i] ((⟨a⟩ : Unary), (⟨b⟩ : Unary))).1, (sqStep^[i] ((⟨a⟩ : Unary), (⟨b⟩ : Unary))).2) from rfl,
      h1, e]
    rw [pairCode_length, unaryCode_length, e]
    simp only [TimeBound.eval_mul, TimeBound.eval_numeral, TimeBound.eval_variable]
    omega
  have h := Poly.snd.comp (hit.comp (show Poly (fun u : Unary => (u, (u, Unary.mk 0))) by fun_prop))
  refine h.of_eq ?_
  intro u
  obtain ⟨n⟩ := u
  simp only [sqStep_iter]
  congr 1
  exact min_eq_right (Nat.sqrt_le_self n)

end L35
end OAI.RationalHitting.StackLanguage


set_option autoImplicit false

namespace OAI.RationalHitting.StackLanguage

namespace L35
open SignFreeOracle.Separation.ExplicitBase

def gU (n : Unary) : Unary :=
  Unary.mk ((Unary.mk 100).val * n.val * n.val * (Unary.mk ((Unary.mk (Nat.sqrt n.val)).val + 1)).val *
    (Unary.mk (Nat.log 2 n.val + 1)).val)

theorem gU_poly : Poly gU := by
  unfold gU
  have hs : Poly (fun n : Unary => Unary.mk ((Unary.mk (Nat.sqrt n.val)).val + 1)) := usucc sqrtP
  have hl : Poly (fun n : Unary => Unary.mk (Nat.log 2 n.val + 1)) := usucc (ulog Poly.id)
  exact umul (umul (umul (umul (Poly.const _) Poly.id) Poly.id) hs) hl

lemma gU_val (n : ℕ) : (gU (Unary.mk n)).val = girthBound n := by
  simp only [gU, girthBound, L0]; ring

def midF (p : Unary × Unary) : Unary × (Unary × SState) :=
  (Unary.mk (p.1.val * p.1.val), (Unary.mk 1, ((p.2, (p.1, gU p.2)), (Unary.mk 0, false))))

theorem midF_poly : Poly midF := by
  unfold midF
  have hg : Poly (fun p : Unary × Unary => gU p.2) := gU_poly.comp Poly.snd
  have hm : Poly (fun p : Unary × Unary => Unary.mk (p.1.val * p.1.val)) :=
    umul (f := fun p : Unary × Unary => p.1) (g := fun p : Unary × Unary => p.1) Poly.fst Poly.fst
  exact hm.pair ((Poly.const _).pair ((Poly.snd.pair (Poly.fst.pair hg)).pair (Poly.const _)))

noncomputable def pipeline : Exec (code : BitWord → List Bool) (code : BitWord → List Bool)
    (outF ∘ (fun a : Unary × SState => sstep^[a.1.val] a.2) ∘
      (fun a : Unary × (Unary × SState) => (dblF)^[a.1.val] a.2) ∘ midF ∘
      (fun a : Unary × (Unary × Unary) => (dblF)^[a.1.val] a.2) ∘ initF) :=
  (Exec.ofPoly outF_poly).comp ((Exec.iterPoly sstep_poly).comp ((Exec.iterPoly dblF_poly).comp
    ((Exec.ofPoly midF_poly).comp ((Exec.iterPoly dblF_poly).comp (Exec.ofPoly initF_poly)))))

lemma pipeline_value (x : List Bool) :
    ((outF ∘ (fun a : Unary × SState => sstep^[a.1.val] a.2) ∘
      (fun a : Unary × (Unary × SState) => (dblF)^[a.1.val] a.2) ∘ midF ∘
      (fun a : Unary × (Unary × Unary) => (dblF)^[a.1.val] a.2) ∘ initF) (BitWord.mk x)).val =
      baseOutput x.length := by
  have hE : x.length * x.length * x.length * ((Nat.log 2 x.length + 1) * (Nat.log 2 x.length + 1)) =
      expo x.length := by simp only [expo, L0]; ring
  simp only [Function.comp, initF, hE, dblF_iter, mul_one, midF]
  rw [show (2 ^ expo x.length) = baseN x.length from rfl]
  rw [sstep_iter]
  simp only [outF, gU_val, baseOutput, baseTable, searchResult]

end L35
end OAI.RationalHitting.StackLanguage

open OAI.RationalHitting.StackLanguage in
theorem L35_program_exists :
    ∃ (r : ℕ) (p : OAI.RationalHitting.StackLanguage.Program (Fin r)) (ki ko : Fin r),
      ∀ x : List Bool, ∃ t : ℕ,
        OAI.RationalHitting.StackLanguage.Eval p (OAI.RationalHitting.StackLanguage.single ki x)
          (OAI.RationalHitting.StackLanguage.single ko
            (SignFreeOracle.Separation.ExplicitBase.baseOutput x.length)) t := by
  have E := L35.pipeline.recode (fun x : List Bool => x) (code : BitWord → List Bool) _ BitWord.mk
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨r, p, ki, ko, h⟩ := exec_to_fin E
  refine ⟨r, p, ki, ko, fun x => ?_⟩
  obtain ⟨t, ht⟩ := h x
  refine ⟨t, ?_⟩
  have hv := L35.pipeline_value x
  change OAI.RationalHitting.StackLanguage.Eval p _ (OAI.RationalHitting.StackLanguage.single ko
    ((_ : BitWord).val)) t at ht
  rw [hv] at ht
  exact ht


theorem solution :
    ∃ (r : ℕ) (p : OAI.RationalHitting.StackLanguage.Program (Fin r)) (ki ko : Fin r),
      ∀ x : List Bool, ∃ t : ℕ,
        OAI.RationalHitting.StackLanguage.Eval p (OAI.RationalHitting.StackLanguage.single ki x)
          (OAI.RationalHitting.StackLanguage.single ko
            (SignFreeOracle.Separation.ExplicitBase.baseOutput x.length)) t :=
  L35_program_exists

