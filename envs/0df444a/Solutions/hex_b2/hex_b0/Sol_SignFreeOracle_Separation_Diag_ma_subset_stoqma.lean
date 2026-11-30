-- Prove2me | solution 1 for SignFreeOracle.Separation.Diag.ma_subset_stoqma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:16:38.24858+00:00
-- url     : https://prove2.me/submissions/114165fc-f10c-4621-b602-15d15aca7572

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004
import Theorems.hex_64.hex_73.Thm_SignFreeOracle_OTMKit_otm_of_poly_unary
import Theorems.hex_c6.hex_bc.Thm_SignFreeOracle_OTMKit_efficientThreshold_dyadic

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

namespace SignFreeOracle.Separation.MAS

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

section generic
variable {N : ℕ}

theorem flip_flip (O : Oracle) (g : StoqGate N) (z : Bits N) : g.flip O (g.flip O z) = z := by
  cases g with
  | x t =>
    simp only [StoqGate.flip]
    rw [Function.update_idem, Function.update_self, Bool.not_not, Function.update_eq_self]
  | cnot c t hct =>
    simp only [StoqGate.flip]
    rw [Function.update_idem, Function.update_self, Function.update_of_ne hct, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false, Function.update_eq_self]
  | toffoli a b t hab hat hbt =>
    simp only [StoqGate.flip]
    rw [Function.update_idem, Function.update_self, Function.update_of_ne hat,
      Function.update_of_ne hbt, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
      Function.update_eq_self]
  | query address target hnd hsep =>
    simp only [StoqGate.flip]
    have hmap : address.map (Function.update z target
        (xor (z target) (O (address.map z)))) = address.map z := by
      apply List.map_congr_left
      intro a ha
      exact Function.update_of_ne (fun h => hsep (by rw [← h]; exact ha)) _ _
    rw [Function.update_idem, Function.update_self, hmap, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false, Function.update_eq_self]

def cmp (O : Oracle) : List (StoqGate N) → Bits N → Bits N
  | [], z => z
  | g :: gs, z => g.flip O (cmp O gs z)

theorem foldl_eq (O : Oracle) (gs : List (StoqGate N)) (φ : QState N) :
    gs.foldl (fun st g => g.apply O st) φ = fun z => φ (cmp O gs z) := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons, ih]; rfl

theorem cmp_append (O : Oracle) (l1 l2 : List (StoqGate N)) (z : Bits N) :
    cmp O (l1 ++ l2) z = cmp O l1 (cmp O l2 z) := by
  induction l1 with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, cmp, ih]

theorem cmp_rev_left (O : Oracle) (gs : List (StoqGate N)) (z : Bits N) :
    cmp O gs (cmp O gs.reverse z) = z := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, cmp_append]
    simp only [cmp]
    rw [ih, flip_flip]

theorem cmp_rev_right (O : Oracle) (gs : List (StoqGate N)) (z : Bits N) :
    cmp O gs.reverse (cmp O gs z) = z := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, cmp_append]
    simp only [cmp]
    rw [flip_flip, ih]

def cmpEquiv (O : Oracle) (gs : List (StoqGate N)) : Bits N ≃ Bits N where
  toFun := cmp O gs
  invFun := cmp O gs.reverse
  left_inv z := cmp_rev_right O gs z
  right_inv z := cmp_rev_left O gs z

theorem cmp_xs (O : Oracle) (L : List (Fin N)) (hL : L.Nodup) (z : Bits N) (j : Fin N) :
    cmp O (L.map StoqGate.x) z j = if j ∈ L then !z j else z j := by
  induction L generalizing j with
  | nil => simp [cmp]
  | cons t L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, cmp, StoqGate.flip, Function.update_apply, List.mem_cons]
    by_cases h : j = t
    · subst h
      simp [ih hL.2, hL.1]
    · simp [h, ih hL.2]

def flipOut (o : Fin N) : Equiv.Perm (Bits N) :=
  Function.Involutive.toPerm (fun z => Function.update z o (!z o)) (by
    intro z
    simp only
    rw [Function.update_idem, Function.update_self, Bool.not_not, Function.update_eq_self])

theorem flipOut_apply (o : Fin N) (z : Bits N) : flipOut o z = Function.update z o (!z o) := rfl

end generic

noncomputable def wl (i m : ℕ) : ℕ := (maEnum i).witnessLength.eval m
noncomputable def rl (i m : ℕ) : ℕ := (maEnum i).randomLength.eval m
noncomputable def pd (i m : ℕ) : ℕ := (maEnum i).clock.eval m ^ 2

noncomputable abbrev NN (i m : ℕ) : ℕ := m + wl i m + (i + m + pd i m + 5) + (rl i m + 1)

theorem NN_eq (i m : ℕ) : NN i m = m + wl i m + (i + m + pd i m + 5) + (rl i m + 1) := rfl

noncomputable def wr (i m c : ℕ) : Fin (NN i m) := ⟨c % NN i m, Nat.mod_lt _ (by rw [NN_eq]; omega)⟩

theorem wr_val (i m c : ℕ) (h : c < NN i m) : (wr i m c).val = c := Nat.mod_eq_of_lt h

def blk (a n : ℕ) : List ℕ := (List.range n).map (fun j => a + j)

theorem mem_blk (a n c : ℕ) : c ∈ blk a n ↔ a ≤ c ∧ c < a + n := by
  simp only [blk, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨c - a, by omega, by omega⟩

theorem nodup_blk (a n : ℕ) : (blk a n).Nodup :=
  List.nodup_range.map (fun x y h => by simpa using h)

theorem length_blk (a n : ℕ) : (blk a n).length = n := by simp [blk]

noncomputable def onesNat (i m : ℕ) : List ℕ :=
  blk (m + wl i m + 3) i ++ blk (m + wl i m + 4 + i) m

noncomputable def addrNat (i m : ℕ) : List ℕ :=
  [m + wl i m + 2] ++ blk (m + wl i m + 3) i ++ [m + wl i m + 3 + i] ++
    blk (m + wl i m + 4 + i) m ++ [m + wl i m + 4 + i + m] ++ blk 0 m ++ blk m (wl i m) ++
    blk (m + wl i m + (i + m + pd i m + 5) + 1) (rl i m) ++ blk (m + wl i m + 5 + i + m) (pd i m)

theorem mem_onesNat (i m c : ℕ) : c ∈ onesNat i m ↔
    (m + wl i m + 3 ≤ c ∧ c < m + wl i m + 3 + i) ∨
      (m + wl i m + 4 + i ≤ c ∧ c < m + wl i m + 4 + i + m) := by
  simp only [onesNat, List.mem_append, mem_blk]

theorem mem_addrNat (i m c : ℕ) : c ∈ addrNat i m ↔
    (m + wl i m + 2 ≤ c ∧ c < m + wl i m + 5 + i + m) ∨ c < m + wl i m ∨
    (m + wl i m + (i + m + pd i m + 5) + 1 ≤ c ∧
      c < m + wl i m + (i + m + pd i m + 5) + 1 + rl i m) ∨
    (m + wl i m + 5 + i + m ≤ c ∧ c < m + wl i m + 5 + i + m + pd i m) := by
  simp only [addrNat, List.mem_append, mem_blk, List.mem_singleton]
  omega

theorem onesNat_nodup (i m : ℕ) : (onesNat i m).Nodup := by
  unfold onesNat
  rw [List.nodup_append]
  refine ⟨nodup_blk _ _, nodup_blk _ _, ?_⟩
  intro a ha b hb
  rw [mem_blk] at ha hb
  omega

theorem addrNat_nodup (i m : ℕ) : (addrNat i m).Nodup := by
  unfold addrNat
  simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, nodup_blk, List.mem_append,
    mem_blk, List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true, true_and]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
  · intros; omega

theorem onesNat_lt (i m c : ℕ) (h : c ∈ onesNat i m) : c < NN i m := by
  rw [mem_onesNat] at h; rw [NN_eq]; omega

theorem addrNat_lt (i m c : ℕ) (h : c ∈ addrNat i m) : c < NN i m := by
  rw [mem_addrNat] at h; rw [NN_eq]; omega

theorem mem_map_wr (i m : ℕ) (L : List ℕ) (hL : ∀ c ∈ L, c < NN i m) (j : Fin (NN i m)) :
    j ∈ L.map (wr i m) ↔ j.val ∈ L := by
  constructor
  · rintro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    rwa [wr_val _ _ _ (hL c hc)]
  · intro h
    exact List.mem_map.2 ⟨j.val, h, Fin.ext (wr_val _ _ _ (hL _ h))⟩

theorem nodup_map_wr (i m : ℕ) (L : List ℕ) (hL : ∀ c ∈ L, c < NN i m) (hn : L.Nodup) :
    (L.map (wr i m)).Nodup := by
  refine hn.map_on ?_
  intro a ha b hb h
  have := congrArg Fin.val h
  rwa [wr_val _ _ _ (hL a ha), wr_val _ _ _ (hL b hb)] at this

noncomputable def addr (i m : ℕ) : List (Fin (NN i m)) := (addrNat i m).map (wr i m)

theorem addr_nodup (i m : ℕ) : (addr i m).Nodup :=
  nodup_map_wr i m _ (addrNat_lt i m) (addrNat_nodup i m)

theorem acc_not_mem (i m : ℕ) : wr i m (m + wl i m) ∉ addr i m := by
  intro h
  rw [addr, mem_map_wr i m _ (addrNat_lt i m), wr_val _ _ _ (by rw [NN_eq]; omega),
    mem_addrNat] at h
  omega

theorem wr_ne (i m c d : ℕ) (hc : c < NN i m) (hd : d < NN i m) (h : c ≠ d) :
    wr i m c ≠ wr i m d := by
  intro e
  have := congrArg Fin.val e
  rw [wr_val _ _ _ hc, wr_val _ _ _ hd] at this
  exact h this

noncomputable def qGate (i m : ℕ) : StoqGate (NN i m) :=
  StoqGate.query (addr i m) (wr i m (m + wl i m)) (addr_nodup i m) (acc_not_mem i m)

noncomputable def aGate (i m : ℕ) : StoqGate (NN i m) := StoqGate.x (wr i m (m + wl i m))

noncomputable def tGate (i m : ℕ) : StoqGate (NN i m) :=
  StoqGate.toffoli (wr i m (m + wl i m)) (wr i m (m + wl i m + (i + m + pd i m + 5)))
    (wr i m (m + wl i m + 1))
    (wr_ne _ _ _ _ (by rw [NN_eq]; omega) (by rw [NN_eq]; omega) (by omega))
    (wr_ne _ _ _ _ (by rw [NN_eq]; omega) (by rw [NN_eq]; omega) (by omega))
    (wr_ne _ _ _ _ (by rw [NN_eq]; omega) (by rw [NN_eq]; omega) (by omega))

noncomputable def xsGates (i m : ℕ) : List (StoqGate (NN i m)) :=
  ((onesNat i m).map (wr i m)).map StoqGate.x

noncomputable def gates (i m : ℕ) : List (StoqGate (NN i m)) :=
  xsGates i m ++ [qGate i m, aGate i m, tGate i m]

noncomputable def circ (i m : ℕ) : StoqCircuit m where
  witness := wl i m
  zeros := i + m + pd i m + 5
  plus := rl i m + 1
  output := wr i m (m + wl i m + (i + m + pd i m + 5))
  gates := gates i m

noncomputable def svN (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m))
    (b a u : Bool) (c : ℕ) : Bool :=
  if h1 : c < m then x ⟨c, h1⟩
  else if h2 : c < m + wl i m then w ⟨c - m, by omega⟩
  else if c = m + wl i m then a
  else if c = m + wl i m + 1 then u
  else if (m + wl i m + 3 ≤ c ∧ c < m + wl i m + 3 + i) ∨
      (m + wl i m + 4 + i ≤ c ∧ c < m + wl i m + 4 + i + m) then b
  else if c < m + wl i m + (i + m + pd i m + 5) then false
  else if c = m + wl i m + (i + m + pd i m + 5) then o
  else if h3 : c - (m + wl i m + (i + m + pd i m + 5)) - 1 < rl i m then
    r ⟨c - (m + wl i m + (i + m + pd i m + 5)) - 1, h3⟩
  else false

noncomputable def sv (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m))
    (b a u : Bool) : Bits (NN i m) := fun j => svN i m x w o r b a u j.val

theorem sv_wr (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m))
    (b a u : Bool) (c : ℕ) (hc : c < NN i m) :
    sv i m x w o r b a u (wr i m c) = svN i m x w o r b a u c := by
  simp only [sv, wr_val _ _ _ hc]

section states
variable (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m)) (b a u : Bool)

theorem upd_acc (a' : Bool) :
    Function.update (sv i m x w o r b a u) (wr i m (m + wl i m)) a' = sv i m x w o r b a' u := by
  funext j
  have hv : (wr i m (m + wl i m)).val = m + wl i m := wr_val _ _ _ (by rw [NN_eq]; omega)
  rw [Function.update_apply]
  by_cases hj : j.val = m + wl i m
  · rw [if_pos (Fin.ext (hj.trans hv.symm))]
    simp only [sv, svN]
    rw [dif_neg (by omega), dif_neg (by omega), if_pos hj]
  · rw [if_neg (fun h => hj (by rw [h, hv]))]
    simp only [sv, svN]
    split_ifs <;> first | rfl | omega

theorem upd_junk (u' : Bool) :
    Function.update (sv i m x w o r b a u) (wr i m (m + wl i m + 1)) u' =
      sv i m x w o r b a u' := by
  funext j
  have hv : (wr i m (m + wl i m + 1)).val = m + wl i m + 1 := wr_val _ _ _ (by rw [NN_eq]; omega)
  rw [Function.update_apply]
  by_cases hj : j.val = m + wl i m + 1
  · rw [if_pos (Fin.ext (hj.trans hv.symm))]
    simp only [sv, svN]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos hj]
  · rw [if_neg (fun h => hj (by rw [h, hv]))]
    simp only [sv, svN]
    split_ifs <;> first | rfl | omega

theorem upd_out (o' : Bool) :
    Function.update (sv i m x w o r b a u) (wr i m (m + wl i m + (i + m + pd i m + 5))) o' =
      sv i m x w o' r b a u := by
  funext j
  have hv : (wr i m (m + wl i m + (i + m + pd i m + 5))).val =
      m + wl i m + (i + m + pd i m + 5) := wr_val _ _ _ (by rw [NN_eq]; omega)
  rw [Function.update_apply]
  by_cases hj : j.val = m + wl i m + (i + m + pd i m + 5)
  · rw [if_pos (Fin.ext (hj.trans hv.symm))]
    simp only [sv, svN]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos hj]
  · rw [if_neg (fun h => hj (by rw [h, hv]))]
    simp only [sv, svN]
    split_ifs <;> first | rfl | omega

theorem sv_acc : sv i m x w o r b a u (wr i m (m + wl i m)) = a := by
  rw [sv_wr _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
  simp only [svN]
  rw [dif_neg (by omega), dif_neg (by omega), if_pos trivial]

theorem sv_junk : sv i m x w o r b a u (wr i m (m + wl i m + 1)) = u := by
  rw [sv_wr _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
  simp only [svN]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos trivial]

theorem sv_out : sv i m x w o r b a u (wr i m (m + wl i m + (i + m + pd i m + 5))) = o := by
  rw [sv_wr _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
  simp only [svN]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos trivial]

theorem xs_sv (L : List (Fin (NN i m))) (hL : L.Nodup) (hm : ∀ j, j ∈ L ↔ j.val ∈ onesNat i m)
    (O : Oracle) : cmp O (L.map StoqGate.x) (sv i m x w o r b a u) = sv i m x w o r (!b) a u := by
  funext j
  rw [cmp_xs O L hL]
  simp only [hm, mem_onesNat]
  simp only [sv, svN]
  split_ifs <;> first | rfl | omega

end states

noncomputable def addrStr (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (r : Bits (rl i m)) : Str :=
  [false] ++ List.replicate i true ++ [false] ++ List.replicate m true ++ [false] ++
    List.ofFn x ++ List.ofFn w ++ List.ofFn r ++ List.replicate (pd i m) false

theorem range_map_eq {α : Type} (n : ℕ) (f : ℕ → α) (l : List α) (hl : l.length = n)
    (h : ∀ j (hj : j < n), f j = l[j]'(by omega)) : (List.range n).map f = l := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h j (by simpa using h1)

theorem addr_map (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m))
    (a u : Bool) : (addr i m).map (sv i m x w o r true a u) = addrStr i m x w r := by
  have key : ∀ (a0 n : ℕ) (l : Str), (∀ c ∈ blk a0 n, c < NN i m) → (hl : l.length = n) →
      (∀ j (hj : j < n), svN i m x w o r true a u (a0 + j) = l[j]'(by omega)) →
      (blk a0 n).map (fun c => sv i m x w o r true a u (wr i m c)) = l := by
    intro a0 n l hlt hl h
    unfold blk
    rw [List.map_map]
    apply range_map_eq n _ l hl
    intro j hj
    simp only [Function.comp]
    rw [sv_wr _ _ _ _ _ _ _ _ _ _ (hlt _ ((mem_blk _ _ _).2 ⟨by omega, by omega⟩))]
    exact h j hj
  have hlt : ∀ c ∈ addrNat i m, c < NN i m := addrNat_lt i m
  unfold addr addrNat addrStr
  simp only [List.map_map, List.map_append, Function.comp_def, List.map_cons, List.map_nil]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  · rw [sv_wr _ _ _ _ _ _ _ _ _ _ (hlt _ (by simp [addrNat]))]
    simp only [svN]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · apply key _ _ _ (fun c hc => hlt c (by simp [addrNat, hc])) (by simp)
    intro j hj
    simp only [svN, List.getElem_replicate]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  · rw [sv_wr _ _ _ _ _ _ _ _ _ _ (hlt _ (by simp [addrNat]))]
    simp only [svN]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · apply key _ _ _ (fun c hc => hlt c (by simp [addrNat, hc])) (by simp)
    intro j hj
    simp only [svN, List.getElem_replicate]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  · rw [sv_wr _ _ _ _ _ _ _ _ _ _ (hlt _ (by simp [addrNat]))]
    simp only [svN]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · apply key _ _ _ (fun c hc => hlt c (by simp [addrNat, hc])) (by simp)
    intro j hj
    simp only [svN, List.getElem_ofFn]
    rw [dif_pos (by omega)]
    congr 1; ext; simp
  · apply key _ _ _ (fun c hc => hlt c (by simp [addrNat, hc])) (by simp)
    intro j hj
    simp only [svN, List.getElem_ofFn]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; simp
  · apply key _ _ _ (fun c hc => hlt c (by simp [addrNat, hc])) (by simp)
    intro j hj
    simp only [svN, List.getElem_ofFn]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    congr 1; ext; simp; omega
  · apply key _ _ _ (fun c hc => hlt c (by simp [addrNat, hc])) (by simp)
    intro j hj
    simp only [svN, List.getElem_replicate]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]

section actions
variable (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m)) (b a u : Bool)
  (O : Oracle)

theorem q_sv : (qGate i m).flip O (sv i m x w o r true a u) =
    sv i m x w o r true (xor a (O (addrStr i m x w r))) u := by
  simp only [qGate, StoqGate.flip]
  rw [addr_map, sv_acc, upd_acc]

theorem a_sv : (aGate i m).flip O (sv i m x w o r b a u) = sv i m x w o r b (!a) u := by
  simp only [aGate, StoqGate.flip]
  rw [sv_acc, upd_acc]

theorem t_sv : (tGate i m).flip O (sv i m x w o r b a u) = sv i m x w o r b a (xor u (a && o)) := by
  simp only [tGate, StoqGate.flip]
  rw [sv_junk, sv_acc, sv_out, upd_junk]

theorem out_sv : flipOut (wr i m (m + wl i m + (i + m + pd i m + 5))) (sv i m x w o r b a u) =
    sv i m x w (!o) r b a u := by
  rw [flipOut_apply, sv_out, upd_out]

theorem xs'_sv : cmp O (xsGates i m) (sv i m x w o r b a u) = sv i m x w o r (!b) a u :=
  xs_sv i m x w o r b a u _ (nodup_map_wr i m _ (onesNat_lt i m) (onesNat_nodup i m))
    (mem_map_wr i m _ (onesNat_lt i m)) O

theorem xsr_sv : cmp O (xsGates i m).reverse (sv i m x w o r b a u) = sv i m x w o r (!b) a u := by
  rw [xsGates, ← List.map_reverse]
  refine xs_sv i m x w o r b a u _ ?_ ?_ O
  · exact List.nodup_reverse.2 (nodup_map_wr i m _ (onesNat_lt i m) (onesNat_nodup i m))
  · intro j
    rw [List.mem_reverse]
    exact mem_map_wr i m _ (onesNat_lt i m) j

theorem Q_sv : cmp O (gates i m) (flipOut (wr i m (m + wl i m + (i + m + pd i m + 5)))
      (cmp O (gates i m).reverse (sv i m x w o r false false false))) =
    sv i m x w (!o) r false false (!(O (addrStr i m x w r))) := by
  simp only [gates, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.singleton_append, cmp_append, cmp]
  rw [xsr_sv, Bool.not_false, q_sv, a_sv, t_sv, out_sv, t_sv, a_sv, q_sv, xs'_sv]
  cases O (addrStr i m x w r) <;> cases o <;> rfl

end actions

def consP (i m : ℕ) (x : Bits m) (y : Bits (NN i m)) : Prop :=
  (∀ t : Fin m, bitAt y t = x t) ∧
    (∀ j : Fin (i + m + pd i m + 5), bitAt y (m + wl i m + j) = false)

theorem bitAt_sv (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m))
    (b a u : Bool) (c : ℕ) (hc : c < NN i m) :
    bitAt (sv i m x w o r b a u) c = svN i m x w o r b a u c := by
  unfold bitAt; rw [dif_pos hc]; rfl

section init
variable (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (o : Bool) (r : Bits (rl i m))

theorem consP_sv : consP i m x (sv i m x w o r false false false) := by
  refine ⟨fun t => ?_, fun j => ?_⟩
  · have := t.isLt
    rw [bitAt_sv _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
    simp only [svN]
    rw [dif_pos t.isLt]
  · have := j.isLt
    rw [bitAt_sv _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
    simp only [svN]
    split_ifs <;> first | rfl | omega

theorem wit_sv (b a u : Bool) : (fun t : Fin (wl i m) => bitAt (sv i m x w o r b a u) (m + t)) = w := by
  funext t
  have := t.isLt
  rw [bitAt_sv _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
  simp only [svN]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1; ext; simp

theorem sv_of_cons (y : Bits (NN i m)) (hy : consP i m x y) :
    sv i m x (fun t => bitAt y (m + t)) (bitAt y (m + wl i m + (i + m + pd i m + 5)))
      (fun t => bitAt y (m + wl i m + (i + m + pd i m + 5) + 1 + t)) false false false = y := by
  have hb : ∀ c (hc : c < NN i m), bitAt y c = y ⟨c, hc⟩ := fun c hc => dif_pos hc
  have hz : ∀ c (hc : c < NN i m), m + wl i m ≤ c → c < m + wl i m + (i + m + pd i m + 5) →
      y ⟨c, hc⟩ = false := by
    intro c hc h1 h2
    have := hy.2 ⟨c - (m + wl i m), by omega⟩
    try simp only at this
    rw [show m + wl i m + (c - (m + wl i m)) = c by omega, hb c hc] at this
    exact this
  funext j
  obtain ⟨j, hjl⟩ := j
  simp only [sv, svN]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have := hy.1 ⟨j, h1⟩
    try simp only at this
    rw [hb j hjl] at this
    exact this.symm
  · rw [show m + (j - m) = j by omega]
    exact hb j hjl
  · exact (hz j hjl (by omega) (by omega)).symm
  · exact (hz j hjl (by omega) (by omega)).symm
  · exact (hz j hjl (by omega) (by omega)).symm
  · exact (hz j hjl (by omega) (by omega)).symm
  · rw [← h7]; exact hb j hjl
  · rw [show m + wl i m + (i + m + pd i m + 5) + 1 + (j - (m + wl i m + (i + m + pd i m + 5)) - 1)
      = j by omega]
    exact hb j hjl
  · exfalso; rw [NN_eq] at hjl; omega

theorem sum_cons {M : Type} [AddCommMonoid M] (g : Bits (NN i m) → M)
    (hg : ∀ y, ¬ consP i m x y → g y = 0) :
    ∑ y, g y = ∑ w : Bits (wl i m), ∑ o : Bool, ∑ r : Bits (rl i m),
      g (sv i m x w o r false false false) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := consP i m x)
    (fun y _ hy => by by_contra hc; exact hy (hg y hc))]
  have e : (∑ w : Bits (wl i m), ∑ o : Bool, ∑ r : Bits (rl i m),
      g (sv i m x w o r false false false)) =
      ∑ p : Bits (wl i m) × Bool × Bits (rl i m), g (sv i m x p.1 p.2.1 p.2.2 false false false) := by
    simp only [Fintype.sum_prod_type]
  rw [e]
  refine Finset.sum_nbij' (fun y => ((fun t => bitAt y (m + t)),
      bitAt y (m + wl i m + (i + m + pd i m + 5)),
      (fun t => bitAt y (m + wl i m + (i + m + pd i m + 5) + 1 + t))))
    (fun p => sv i m x p.1 p.2.1 p.2.2 false false false) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro p _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, consP_sv i m x _ _ _⟩
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact sv_of_cons i m x y hy.2
  · intro p _
    obtain ⟨w', o', r'⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨wit_sv i m x w' o' r' false false false, ?_, funext fun t => ?_⟩
    · rw [bitAt_sv _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
      simp only [svN]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos trivial]
    · have := t.isLt
      rw [bitAt_sv _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)]
      simp only [svN]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp; omega
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact congrArg g (sv_of_cons i m x y hy.2).symm

theorem init_zero (ψ : QState (wl i m)) (y : Bits (NN i m)) (h : ¬ consP i m x y) :
    (circ i m).initial x ψ y = 0 := by
  unfold StoqCircuit.initial
  dsimp only [circ]
  split_ifs with hc
  · exact absurd hc h
  · exact if_neg hc

theorem init_sv (ψ : QState (wl i m)) :
    (circ i m).initial x ψ (sv i m x w o r false false false) =
      ψ w / ((Real.sqrt ((2 : ℝ) ^ (rl i m + 1)) : ℝ) : ℂ) := by
  unfold StoqCircuit.initial
  dsimp only [circ]
  split_ifs with hc
  · exact (if_pos hc).trans (congrArg (fun v => ψ v / _) (wit_sv i m x w o r false false false))
  · exact absurd (consP_sv i m x w o r) hc

theorem init_sv_junk (ψ : QState (wl i m)) :
    (circ i m).initial x ψ (sv i m x w o r false false true) = 0 := by
  unfold StoqCircuit.initial
  dsimp only [circ]
  split_ifs with hc
  · exfalso
    have h2 := hc.2 ⟨1, by omega⟩
    have this : bitAt (sv i m x w o r false false true) (m + wl i m + 1) = false := h2
    rw [bitAt_sv _ _ _ _ _ _ _ _ _ _ (by rw [NN_eq]; omega)] at this
    simp only [svN] at this
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos trivial] at this
    exact absurd this (by decide)
  · exact if_neg hc

end init

theorem normSq_div_sqrt (z : ℂ) (n : ℕ) :
    Complex.normSq (z / ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) = Complex.normSq z / 2 ^ n := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]

theorem card_bits (n : ℕ) : (Finset.univ : Finset (Bits n)).card = 2 ^ n := by
  simp [Finset.card_univ, Fintype.card_fun]

theorem fcard_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Fintype.card_fun]

theorem accept_formula (i m : ℕ) (O : Oracle) (x : Bits m) (ψ : QState (wl i m)) :
    (circ i m).accept O x ψ = (∑ w, Complex.normSq (ψ w) + ∑ w, Complex.normSq (ψ w) *
      (((Finset.univ.filter fun r : Bits (rl i m) => O (addrStr i m x w r) = true).card : ℝ) /
        2 ^ rl i m)) / 2 := by
  classical
  set ψ0 : QState (NN i m) := (circ i m).initial x ψ with hψ0
  set gs := gates i m with hgs
  set Xo := flipOut (wr i m (m + wl i m + (i + m + pd i m + 5))) with hXo
  set E := cmpEquiv O gs with hE
  have hacc : (circ i m).accept O x ψ =
      (∑ z, ‖ψ0 (cmp O gs z) + ψ0 (cmp O gs (Xo z))‖ ^ 2) / 4 := by
    simp only [StoqCircuit.accept, foldl_eq]
    rfl
  have hsum : ∑ z, ‖ψ0 (cmp O gs z) + ψ0 (cmp O gs (Xo z))‖ ^ 2 =
      ∑ y, ‖ψ0 y + ψ0 (cmp O gs (Xo (cmp O gs.reverse y)))‖ ^ 2 := by
    rw [← Equiv.sum_comp E.symm]
    apply Finset.sum_congr rfl
    intro y _
    show ‖ψ0 (cmp O gs (cmp O gs.reverse y)) + ψ0 (cmp O gs (Xo (cmp O gs.reverse y)))‖ ^ 2 = _
    rw [cmp_rev_left]
  rw [hacc, hsum]
  have expand : ∀ y, ‖ψ0 y + ψ0 (cmp O gs (Xo (cmp O gs.reverse y)))‖ ^ 2 =
      Complex.normSq (ψ0 y) + Complex.normSq (ψ0 (cmp O gs (Xo (cmp O gs.reverse y)))) +
        2 * (ψ0 y * (starRingEnd ℂ) (ψ0 (cmp O gs (Xo (cmp O gs.reverse y))))).re := by
    intro y; rw [Complex.sq_norm, Complex.normSq_add]
  simp only [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : ∑ y, Complex.normSq (ψ0 (cmp O gs (Xo (cmp O gs.reverse y)))) =
      ∑ y, Complex.normSq (ψ0 y) :=
    Equiv.sum_comp (E.symm.trans (Xo.trans E)) (fun y => Complex.normSq (ψ0 y))
  have hA : ∑ y, Complex.normSq (ψ0 y) = ∑ w, Complex.normSq (ψ w) := by
    rw [sum_cons i m x (fun y => Complex.normSq (ψ0 y))
      (fun y hy => by simp only [hψ0, init_zero i m x ψ y hy, map_zero])]
    apply Finset.sum_congr rfl
    intro w _
    simp only [hψ0, init_sv, normSq_div_sqrt, Finset.sum_const, card_bits, Finset.card_univ, fcard_bits,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hC : ∑ y, (ψ0 y * (starRingEnd ℂ) (ψ0 (cmp O gs (Xo (cmp O gs.reverse y))))).re =
      ∑ w, Complex.normSq (ψ w) *
      (((Finset.univ.filter fun r : Bits (rl i m) => O (addrStr i m x w r) = true).card : ℝ) /
        2 ^ rl i m) := by
    rw [sum_cons i m x (fun y => (ψ0 y * (starRingEnd ℂ) (ψ0 (cmp O gs (Xo (cmp O gs.reverse y))))).re)
      (fun y hy => by simp only [hψ0, init_zero i m x ψ y hy, zero_mul, Complex.zero_re])]
    apply Finset.sum_congr rfl
    intro w _
    have per : ∀ o r, (ψ0 (sv i m x w o r false false false) * (starRingEnd ℂ)
        (ψ0 (cmp O gs (Xo (cmp O gs.reverse (sv i m x w o r false false false)))))).re =
        if O (addrStr i m x w r) = true then Complex.normSq (ψ w) / 2 ^ (rl i m + 1) else 0 := by
      intro o r
      rw [hgs, hXo, Q_sv i m x w o r O]
      cases hA : O (addrStr i m x w r)
      · simp only [Bool.not_false, hψ0, init_sv, init_sv_junk, map_zero, mul_zero, Complex.zero_re,
          Bool.false_eq_true, if_false]
      · simp only [Bool.not_true, hψ0, init_sv, Complex.mul_conj, Complex.ofReal_re,
          normSq_div_sqrt, if_true]
    simp only [per, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_bool]
    rw [pow_succ]
    field_simp
    ring
  rw [hB, hA, hC]
  ring

theorem parseNat_rep (n : ℕ) (l : Str) :
    parseNat (List.replicate n true ++ false :: l) = some (n, l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, parseNat, ih]

theorem joined_unfold (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (rest : Str) :
    joinedOracle Gs πs (false :: rest) =
      simAnswer (fun s' => if s'.length < rest.length + 1 then joinedOracle Gs πs s' else false)
        rest := by
  unfold joinedOracle
  rw [WellFounded.fix_eq]
  rfl

theorem readBits_length {g : ℕ} (tape : ℤ → Fin (g + 3)) (hi : ℤ) :
    (OTM.readBits tape hi).length ≤ (hi + 1).toNat := by
  unfold OTM.readBits List.reduceOption
  refine (List.length_filterMap_le _ _).trans ((List.takeWhile_sublist _).length_le.trans ?_)
  simp

theorem step_congr (M : OTM) (O O' : Oracle) (c : M.Cfg)
    (h : O' (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    M.step O' c = M.step O c := by
  unfold OTM.step
  rw [h]

theorem step_inv (M : OTM) (O : Oracle) (c : M.Cfg) (t : ℕ) (h1 : c.qh ≤ c.qhi)
    (h2 : c.qhi ≤ t) : (M.step O c).qh ≤ (M.step O c).qhi ∧ (M.step O c).qhi ≤ t + 1 := by
  unfold OTM.step
  by_cases hs : c.state = 1 ∨ c.state = 2
  · rw [if_pos hs]; exact ⟨h1, by omega⟩
  · rw [if_neg hs]
    by_cases hq : c.state = 3
    · rw [if_pos hq]; exact ⟨h1, show c.qhi ≤ (t : ℤ) + 1 by omega⟩
    · rw [if_neg hq]
      refine ⟨le_max_right _ _, max_le (by omega) ?_⟩
      have := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      omega

theorem run_local (M : OTM) (O O' : Oracle) (x : Str) (T L : ℕ) (hT : T ≤ L)
    (h : ∀ s : Str, s.length ≤ L → O' s = O s) :
    ∀ t, t ≤ T → M.runCfg O' x t = M.runCfg O x t ∧
      (M.runCfg O x t).qh ≤ (M.runCfg O x t).qhi ∧ (M.runCfg O x t).qhi ≤ t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, le_refl _, le_refl _⟩
  | succ t ih =>
    intro ht
    obtain ⟨e, h1, h2⟩ := ih (by omega)
    have hrun : ∀ P : Oracle, M.runCfg P x (t + 1) = M.step P (M.runCfg P x t) := by
      intro P; simp only [OTM.runCfg, Function.iterate_succ_apply']
    rw [hrun O', hrun O, e]
    have hl : (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ L := by
      refine (readBits_length _ _).trans ?_
      have : ((M.runCfg O x t).qhi + 1).toNat ≤ t + 1 := by
        rw [Int.toNat_le]; push_cast; omega
      omega
    refine ⟨step_congr M O O' _ (h _ hl), step_inv M O _ t h1 h2⟩

theorem result_local (M : OTM) (O O' : Oracle) (x : Str) (T L : ℕ) (hT : T ≤ L)
    (h : ∀ s : Str, s.length ≤ L → O' s = O s) : M.result O' x T = M.result O x T := by
  unfold OTM.result
  rw [(run_local M O O' x T L hT h T le_rfl).1]

theorem addrStr_eq (i m : ℕ) (x : Bits m) (w : Bits (wl i m)) (r : Bits (rl i m)) :
    addrStr i m x w r = false :: (List.replicate i true ++ false :: (List.replicate m true ++
      false :: (List.ofFn x ++ List.ofFn w ++ List.ofFn r ++ List.replicate (pd i m) false))) := by
  simp [addrStr]

theorem oracle_bit (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (i m : ℕ) (x : Bits m) (w : Bits (wl i m))
    (r : Bits (rl i m)) :
    joinedOracle Gs πs (addrStr i m x w r) =
      decide ((maEnum i).machine.result (joinedOracle Gs πs)
        (tup [List.ofFn x, List.ofFn w, List.ofFn r]) ((maEnum i).clock.eval m) = some true) := by
  rw [addrStr_eq, joined_unfold]
  set rest2 := List.ofFn x ++ List.ofFn w ++ List.ofFn r ++ List.replicate (pd i m) false
    with hrest2
  set rest := List.replicate i true ++ false :: (List.replicate m true ++ false :: rest2) with hrest
  have hlen : rest2.length = m + wl i m + rl i m + pd i m := by
    simp [hrest2]; omega
  unfold simAnswer
  rw [hrest, parseNat_rep]
  simp only
  rw [parseNat_rep]
  simp only
  have hle : m + (maEnum i).witnessLength.eval m + (maEnum i).randomLength.eval m +
      (maEnum i).clock.eval m ^ 2 ≤ rest2.length := by
    rw [hlen]; simp [wl, rl, pd]
  rw [if_pos hle]
  have h1 : rest2.take m = List.ofFn x := by
    rw [hrest2, List.append_assoc, List.append_assoc, List.take_left' (by simp)]
  have h2 : (rest2.drop m).take ((maEnum i).witnessLength.eval m) = List.ofFn w := by
    rw [hrest2, List.append_assoc, List.append_assoc, List.drop_left' (by simp),
      List.take_left' (by rw [List.length_ofFn]; rfl)]
  have h3 : (rest2.drop (m + (maEnum i).witnessLength.eval m)).take
      ((maEnum i).randomLength.eval m) = List.ofFn r := by
    rw [hrest2, List.append_assoc, List.append_assoc, ← List.append_assoc (List.ofFn x),
      List.drop_left' (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; rfl),
      List.take_left' (by rw [List.length_ofFn]; rfl)]
  rw [h1, h2, h3]
  congr 2
  apply result_local _ _ _ _ _ rest.length
  · have hT : (maEnum i).clock.eval m ≤ pd i m := by
      unfold pd; rw [sq]; exact Nat.le_mul_self _
    rw [hrest]; simp; omega
  · intro s hs
    rw [if_pos (by rw [← hrest]; omega)]

noncomputable def codeF (i m : ℕ) : List Bool :=
  codeNat m ++ codeNat (wl i m) ++ codeNat (i + m + pd i m + 5) ++ codeNat (rl i m + 1) ++
    codeNat (m + wl i m + (i + m + pd i m + 5)) ++ codeNat (i + m + 3) ++
    (((onesNat i m).map (fun c => codeNat 0 ++ codeNat c)).flatten ++
      ((codeNat 3 ++ codeNat (i + m + 3 + m + wl i m + rl i m + pd i m) ++
          ((addrNat i m).map codeNat).flatten ++ codeNat (m + wl i m)) ++
        ((codeNat 0 ++ codeNat (m + wl i m)) ++
          (codeNat 2 ++ codeNat (m + wl i m) ++ codeNat (m + wl i m + (i + m + pd i m + 5)) ++
            codeNat (m + wl i m + 1)))))

theorem code_eq (i m : ℕ) : (circ i m).code = codeF i m := by
  have hx : List.map StoqGate.code (List.map StoqGate.x (List.map (wr i m) (onesNat i m))) =
      (onesNat i m).map (fun c => codeNat 0 ++ codeNat c) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp, StoqGate.code, wr_val _ _ _ (onesNat_lt i m c hc)]
  have haddr : (do let a ← addr i m; pure (a : ℕ)) = addrNat i m := by
    rw [bind_pure_comp, List.map_eq_map, addr, List.map_map]
    conv_rhs => rw [← List.map_id (addrNat i m)]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp, id, wr_val _ _ _ (addrNat_lt i m c hc)]
  have hal : (addr i m).length = i + m + 3 + m + wl i m + rl i m + pd i m := by
    simp only [addr, addrNat, List.length_map, List.length_append, length_blk, List.length_cons,
      List.length_nil]
    omega
  have hol : (onesNat i m).length = i + m := by
    simp only [onesNat, List.length_append, length_blk]
  have v1 : (wr i m (m + wl i m)).val = m + wl i m := wr_val _ _ _ (by rw [NN_eq]; omega)
  have v2 : (wr i m (m + wl i m + 1)).val = m + wl i m + 1 := wr_val _ _ _ (by rw [NN_eq]; omega)
  have v3 : (wr i m (m + wl i m + (i + m + pd i m + 5))).val = m + wl i m + (i + m + pd i m + 5) :=
    wr_val _ _ _ (by rw [NN_eq]; omega)
  simp only [StoqCircuit.code, circ, gates, xsGates, qGate, aGate, tGate, List.map_append,
    List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append, List.length_map, List.length_cons, List.length_nil, hol]
  simp only [hx, StoqGate.code, haddr, hal, v1, v2, v3, codeF]

end SignFreeOracle.Separation.MAS

namespace SignFreeOracle.Separation.MAS

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag
open OAI.RationalHitting.StackLanguage

def UP (f : ℕ → ℕ) : Prop := Poly (fun a : Unary => Unary.mk (f a.val))
def WP (g : ℕ → List Bool) : Prop := Poly (fun a : Unary => BitWord.mk (g a.val))

theorem UP_congr {f g : ℕ → ℕ} (h : ∀ n, f n = g n) (hf : UP f) : UP g :=
  OAI.RationalHitting.StackLanguage.Poly.of_eq hf (fun a => by rw [h])
theorem WP_congr {f g : ℕ → List Bool} (h : ∀ n, f n = g n) (hf : WP f) : WP g :=
  OAI.RationalHitting.StackLanguage.Poly.of_eq hf (fun a => by rw [h])
theorem UP_const (c : ℕ) : UP (fun _ => c) := OAI.RationalHitting.StackLanguage.Poly.const (Unary.mk c)
theorem UP_id : UP (fun n => n) := OAI.RationalHitting.StackLanguage.Poly.id
theorem UP_add {f g : ℕ → ℕ} (hf : UP f) (hg : UP g) : UP (fun n => f n + g n) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryAdd.comp (OAI.RationalHitting.StackLanguage.Poly.pair hf hg)
theorem UP_mul {f g : ℕ → ℕ} (hf : UP f) (hg : UP g) : UP (fun n => f n * g n) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryMul.comp (OAI.RationalHitting.StackLanguage.Poly.pair hf hg)
theorem UP_pow (k : ℕ) : UP (fun n => n ^ k) := OAI.RationalHitting.StackLanguage.Poly.unaryPow k

theorem UP_poly (p : Polynomial ℕ) : UP (fun n => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact UP_congr (fun n => (Polynomial.eval_add (x := n)).symm) (UP_add hp hq)
  | monomial k c =>
    exact UP_congr (fun n => (Polynomial.eval_monomial (x := n)).symm) (UP_mul (UP_const c) (UP_pow k))

theorem UP_wl (i : ℕ) : UP (fun m => wl i m) := UP_poly _
theorem UP_rl (i : ℕ) : UP (fun m => rl i m) := UP_poly _
theorem UP_pd (i : ℕ) : UP (fun m => pd i m) :=
  UP_congr (fun n => by rw [Polynomial.eval_pow]; rfl) (UP_poly ((maEnum i).clock ^ 2))

theorem WP_app {f g : ℕ → List Bool} (hf : WP f) (hg : WP g) : WP (fun n => f n ++ g n) :=
  OAI.RationalHitting.StackLanguage.Poly.wordAppend.comp (OAI.RationalHitting.StackLanguage.Poly.pair hf hg)

theorem unaryWord : Poly (fun a : Unary => BitWord.mk (List.replicate a.val true)) :=
  (Feasible.id (code : Unary → List Bool)).recode code code _ _root_.id (fun a => rfl) (fun a => rfl)

theorem WP_cw {f : ℕ → ℕ} (hf : UP f) : WP (fun n => codeNat (f n)) := by
  have h1 : WP (fun n => List.replicate (f n) true) := unaryWord.comp hf
  have h2 : WP (fun _ => [false]) := OAI.RationalHitting.StackLanguage.Poly.const (BitWord.mk [false])
  exact WP_app h1 h2

theorem P2_add {b : ℕ → ℕ} (hb : UP b) :
    Poly (fun p : Unary × Unary => Unary.mk (b p.1.val + p.2.val)) :=
  OAI.RationalHitting.StackLanguage.Poly.unaryAdd.comp (OAI.RationalHitting.StackLanguage.Poly.pair (hb.comp OAI.RationalHitting.StackLanguage.Poly.fst) OAI.RationalHitting.StackLanguage.Poly.snd)

theorem WP_flatX (k : ℕ) {n b : ℕ → ℕ} (hn : UP n) (hb : UP b) :
    WP (fun m => (List.range (n m)).flatMap (fun j => codeNat k ++ codeNat (b m + j))) :=
  OAI.RationalHitting.StackLanguage.Poly.wordRange (n := fun a : Unary => n a.val)
    (f := fun p : Unary × Unary => BitWord.mk (codeNat k ++ codeNat (b p.1.val + p.2.val))) hn
    ((WP_app (WP_cw (UP_const k)) (WP_cw UP_id)).comp (P2_add hb))

theorem WP_flatA {n b : ℕ → ℕ} (hn : UP n) (hb : UP b) :
    WP (fun m => (List.range (n m)).flatMap (fun j => codeNat (b m + j))) :=
  OAI.RationalHitting.StackLanguage.Poly.wordRange (n := fun a : Unary => n a.val)
    (f := fun p : Unary × Unary => BitWord.mk (codeNat (b p.1.val + p.2.val))) hn
    ((WP_cw UP_id).comp (P2_add hb))

theorem flat_blk (f : ℕ → List Bool) (a n : ℕ) :
    ((blk a n).map f).flatten = (List.range n).flatMap (fun j => f (a + j)) := by
  simp [blk, List.flatMap_def, List.map_map, Function.comp_def]

noncomputable def codeG (i m : ℕ) : List Bool :=
  codeNat m ++ codeNat (wl i m) ++ codeNat (i + m + pd i m + 5) ++ codeNat (rl i m + 1) ++
    codeNat (m + wl i m + (i + m + pd i m + 5)) ++ codeNat (i + m + 3) ++
    ((List.range i).flatMap (fun j => codeNat 0 ++ codeNat (m + wl i m + 3 + j)) ++
      (List.range m).flatMap (fun j => codeNat 0 ++ codeNat (m + wl i m + 4 + i + j))) ++
    (codeNat 3 ++ codeNat (i + m + 3 + m + wl i m + rl i m + pd i m) ++
      (codeNat (m + wl i m + 2) ++
        (List.range i).flatMap (fun j => codeNat (m + wl i m + 3 + j)) ++
        codeNat (m + wl i m + 3 + i) ++
        (List.range m).flatMap (fun j => codeNat (m + wl i m + 4 + i + j)) ++
        codeNat (m + wl i m + 4 + i + m) ++
        (List.range m).flatMap (fun j => codeNat (0 + j)) ++
        (List.range (wl i m)).flatMap (fun j => codeNat (m + j)) ++
        (List.range (rl i m)).flatMap
          (fun j => codeNat (m + wl i m + (i + m + pd i m + 5) + 1 + j)) ++
        (List.range (pd i m)).flatMap (fun j => codeNat (m + wl i m + 5 + i + m + j))) ++
      codeNat (m + wl i m)) ++
    (codeNat 0 ++ codeNat (m + wl i m)) ++
    (codeNat 2 ++ codeNat (m + wl i m) ++ codeNat (m + wl i m + (i + m + pd i m + 5)) ++
      codeNat (m + wl i m + 1))

theorem codeF_eq (i m : ℕ) : codeF i m = codeG i m := by
  simp only [codeF, codeG, onesNat, addrNat, List.map_append, List.flatten_append, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, flat_blk, List.append_assoc]

theorem codeG_poly (i : ℕ) : WP (codeG i) := by
  show WP (fun m => codeG i m)
  simp only [codeG]
  repeat'
    first
    | apply WP_flatX
    | apply WP_flatA
    | apply WP_cw
    | apply WP_app
  all_goals
    repeat'
      first
      | exact UP_const _
      | exact UP_id
      | exact UP_wl i
      | exact UP_rl i
      | exact UP_pd i
      | apply UP_add

theorem code_poly (i : ℕ) :
    Poly (fun n : Unary => (⟨(circ i n.val).code⟩ : BitWord)) :=
  OAI.RationalHitting.StackLanguage.Poly.of_eq (codeG_poly i) (fun a => by rw [code_eq, codeF_eq])

end SignFreeOracle.Separation.MAS

namespace SignFreeOracle.Separation.MAS

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag

theorem accept_MA (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (i : ℕ) (s : Str) (ψ : QState (wl i s.length)) :
    (circ i s.length).accept (joinedOracle Gs πs) (fun t => s.get t) ψ =
      (∑ w, ‖ψ w‖ ^ 2 + ∑ w, ‖ψ w‖ ^ 2 * (maEnum i).accept (joinedOracle Gs πs) s (List.ofFn w)) / 2 := by
  rw [accept_formula]
  have hs : List.ofFn (fun t : Fin s.length => s.get t) = s := List.ofFn_get s
  have hacc : ∀ w : Bits (wl i s.length),
      (((Finset.univ.filter fun r : Bits (rl i s.length) =>
        joinedOracle Gs πs (addrStr i s.length (fun t => s.get t) w r) = true).card : ℝ) /
          2 ^ rl i s.length) = (maEnum i).accept (joinedOracle Gs πs) s (List.ofFn w) := by
    intro w
    have hf : (Finset.univ.filter fun r : Bits (rl i s.length) =>
        joinedOracle Gs πs (addrStr i s.length (fun t => s.get t) w r) = true) =
        (Finset.univ.filter fun r : Bits (rl i s.length) =>
          (maEnum i).machine.result (joinedOracle Gs πs) (tup [s, List.ofFn w, List.ofFn r])
            ((maEnum i).clock.eval s.length) = some true) := by
      apply Finset.filter_congr
      intro r _
      rw [oracle_bit, hs, decide_eq_true_iff]
    rw [hf]
    simp only [MAVerifier.accept]
    congr
  simp only [hacc, Complex.normSq_eq_norm_sq]

theorem gates_length (i m : ℕ) : (gates i m).length = i + m + 3 := by
  simp only [gates, xsGates, onesNat, List.length_append, List.length_map, length_blk,
    List.length_cons, List.length_nil]

end SignFreeOracle.Separation.MAS

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.Diag
  SignFreeOracle.Separation.MAS

theorem solution (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) :
    MA (joinedOracle Gs πs) ⊆ StoqMA (joinedOracle Gs πs) := by
  intro L hL
  obtain ⟨V, hV⟩ := hL
  obtain ⟨i, rfl⟩ := maEnum_surjective V
  obtain ⟨M, p, hM⟩ := SignFreeOracle.OTMKit.otm_of_poly_unary (fun m => (circ i m).code)
    (code_poly i)
  refine ⟨fun _ => ((13 : ℕ) : ℝ) / 2 ^ 4, fun _ => ((11 : ℕ) : ℝ) / 2 ^ 4, Polynomial.C 8,
    2 * Polynomial.X + (maEnum i).witnessLength + (maEnum i).clock ^ 2 +
      (maEnum i).randomLength + Polynomial.C (i + 6),
    circ i, SignFreeOracle.OTMKit.efficientThreshold_dyadic 13 4,
    SignFreeOracle.OTMKit.efficientThreshold_dyadic 11 4,
    ⟨M, p, fun m => hM (fun _ => false) m⟩, fun m => ?_, fun x => ⟨fun hx => ?_, fun hx ψ hψ => ?_⟩⟩
  · have hev : (2 * Polynomial.X + (maEnum i).witnessLength + (maEnum i).clock ^ 2 +
        (maEnum i).randomLength + Polynomial.C (i + 6)).eval m =
        2 * m + wl i m + pd i m + rl i m + (i + 6) := by
      simp [wl, rl, pd]
    refine ⟨by simp, by norm_num, by norm_num, by norm_num, by simp; norm_num, ?_, ?_⟩
    · show m + wl i m + (i + m + pd i m + 5) + (rl i m + 1) ≤ _
      rw [hev]; omega
    · show (gates i m).length ≤ _
      rw [hev, gates_length]; omega
  · obtain ⟨w0, hw0, hacc⟩ := (hV x).1 hx
    have hl : w0.length = wl i x.length := hw0
    let wb : Bits (wl i x.length) := fun t => w0.get ⟨t.val, by omega⟩
    have hwb : List.ofFn wb = w0 := by
      apply List.ext_getElem (by simp [hl])
      intro j h1 h2
      simp [wb]
    let ψ : QState (wl i x.length) := fun w => if w = wb then 1 else 0
    have hψ1 : ∀ w, ‖ψ w‖ ^ 2 = if w = wb then 1 else 0 := by
      intro w; by_cases h : w = wb <;> simp [ψ, h]
    refine ⟨ψ, ?_, ?_⟩
    · show ∑ z, ‖ψ z‖ ^ 2 = 1
      simp only [hψ1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [accept_MA]
      simp only [hψ1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hwb]
      norm_num
      linarith
  · have hS : ∑ w : Bits (wl i x.length), ‖ψ w‖ ^ 2 = 1 := hψ
    have hno := (hV x).2 hx
    have hT : ∑ w : Bits (wl i x.length),
        ‖ψ w‖ ^ 2 * (maEnum i).accept (joinedOracle Gs πs) x (List.ofFn w) ≤
        ∑ w : Bits (wl i x.length), ‖ψ w‖ ^ 2 * (1 / 3 : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      exact mul_le_mul_of_nonneg_left (hno (List.ofFn w) (by rw [List.length_ofFn]; rfl))
        (sq_nonneg _)
    rw [← Finset.sum_mul, hS] at hT
    refine le_trans (le_of_eq (accept_MA Gs πs i x ψ)) ?_
    show _ ≤ ((11 : ℕ) : ℝ) / 2 ^ 4
    rw [hS]
    norm_num
    linarith
