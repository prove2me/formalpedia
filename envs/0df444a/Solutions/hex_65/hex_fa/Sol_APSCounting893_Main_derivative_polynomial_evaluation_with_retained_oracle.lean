-- Prove2me | solution 1 for APSCounting893.Main.derivative_polynomial_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:05:56.141634+00:00
-- url     : https://prove2.me/submissions/e4ba9e28-5493-4f85-bf4c-ffe94cd95419

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Theorems.hex_f8.hex_7d.Thm_APSCounting893_Main_kronecker_polynomial_evaluation_with_retained_oracle
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boxedDerivativePower (B I : Word → ℕ) (z : Word) : ℕ:=
  boundedKroneckerPower (unframe z,(B (unframe z),I (unframe z)))
def boxedDerivativeDigit (B I : Word → ℕ) (z : Word) : ℕ:=
  ofBits (dropFrame z)/boxedDerivativePower B I z%B (unframe z)
def boxedDerivativeFactor (B I : Word → ℕ) (z : Word) : ℕ:=
  if boxedDerivativeDigit B I z+1 < B (unframe z) then boxedDerivativeDigit B I z+1 else 0
def boxedDerivativeSource (coeff : Word × ℕ → Word) (B I : Word → ℕ) (z : Word) : Word:=
  coeff (unframe z,ofBits (dropFrame z)+boxedDerivativePower B I z)
lemma native_boxedDerivativePower (B I : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativePower B I) encBits encNat :=
  native_boundedKroneckerPower.comp (ComputableTidilyInPolyTime.unframe.prod
    ((hB.comp ComputableTidilyInPolyTime.unframe).prod (hI.comp ComputableTidilyInPolyTime.unframe)))
lemma native_boxedDerivativeDigit (B I : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativeDigit B I) encBits encNat :=
  binary_mod' (binary_div' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (native_boxedDerivativePower B I hB hI)) (hB.comp ComputableTidilyInPolyTime.unframe)
lemma native_boxedDerivativeFactor (B I : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativeFactor B I) encBits encNat :=
  ite_decide (binary_lt' (binary_add' (native_boxedDerivativeDigit B I hB hI) (const 1))
    (hB.comp ComputableTidilyInPolyTime.unframe))
    (binary_add' (native_boxedDerivativeDigit B I hB hI) (const 1)) (const 0)
lemma native_boxedDerivativeSource (coeff : Word × ℕ → Word) (B I : Word → ℕ)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativeSource coeff B I) encBits encBits :=
  hCoeff.comp (ComputableTidilyInPolyTime.unframe.prod
    (binary_add' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
      (native_boxedDerivativePower B I hB hI)))
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main

def kroneckerExponent {n : ℕ} (B : ℕ) (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n,e i*B^i.val
lemma kroneckerExponent_succ {n : ℕ} (B : ℕ) (e : Fin (n+1) → ℕ) :
    kroneckerExponent B e=e 0+B*kroneckerExponent B (fun i : Fin n=>e i.succ) := by
  unfold kroneckerExponent
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma kroneckerExponent_injective {n : ℕ} (B : ℕ) (hB : 0 < B)
    (e f : Fin n → ℕ) (he : ∀ i,e i < B) (hf : ∀ i,f i < B)
    (h : kroneckerExponent B e=kroneckerExponent B f) : e=f := by
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have he0 : e 0=f 0 := by
      have hh := congrArg (fun z : ℕ=>z%B) h
      simpa only [kroneckerExponent_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0),Nat.mod_eq_of_lt (hf 0)] using hh
    have ht : kroneckerExponent B (fun i : Fin n=>e i.succ)=
        kroneckerExponent B (fun i : Fin n=>f i.succ) := by
      rw [kroneckerExponent_succ,kroneckerExponent_succ,he0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have hi := ih (fun i=>e i.succ) (fun i=>f i.succ) (fun i=>he i.succ) (fun i=>hf i.succ) ht
    funext i
    refine Fin.cases he0 (fun j=>congrFun hi j) i
lemma kroneckerExponent_lt {n : ℕ} (B : ℕ) (hB : 0 < B) (e : Fin n → ℕ)
    (he : ∀ i,e i < B) : kroneckerExponent B e < B^n := by
  induction n with
  | zero => simp [kroneckerExponent]
  | succ n ih =>
    rw [kroneckerExponent_succ,pow_succ]
    have ht := ih (fun i=>e i.succ) (fun i=>he i.succ)
    have hz := he 0
    nlinarith
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def boxedExponent {n : ℕ} (B t : ℕ) : Fin n →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>t/B^i.val%B)
lemma boxedExponent_apply {n : ℕ} (B t : ℕ) (i : Fin n) :
    boxedExponent B t i=t/B^i.val%B := Finsupp.equivFunOnFinite_symm_apply_apply _ _
lemma kroneckerExponent_boxed {n : ℕ} (B t : ℕ) (ht : t < B^n) :
    kroneckerExponent B (boxedExponent (n:=n) B t)=t := by
  let a : Fin n → Fin B:=finFunctionFinEquiv.symm ⟨t,ht⟩
  have h:=congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨t,ht⟩ : Fin (B^n)))
  change (∑ i : Fin n,(t/B^i.val%B)*B^i.val)=t at h
  simpa only [boxedExponent,kroneckerExponent,Finsupp.equivFunOnFinite_symm_apply_apply] using h
lemma kroneckerExponent_add_single {n : ℕ} (B : ℕ) (e : Fin n →₀ ℕ) (i : Fin n) :
    kroneckerExponent B (e+Finsupp.single i 1 : Fin n →₀ ℕ)=kroneckerExponent B e+B^i.val := by
  classical
  simp only [kroneckerExponent,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Finsupp.single_eq_of_ne hji]
  · simp
lemma boxedExponent_add_power {n : ℕ} (B t : ℕ) (hB : 0 < B)
    (ht : t < B^n) (i : Fin n)
    (hi : boxedExponent B t i+1 < B) :
    t+B^i.val < B^n ∧
      boxedExponent B (t+B^i.val)=boxedExponent B t+Finsupp.single i 1 := by
  classical
  have hBounds : ∀ j : Fin n,(boxedExponent B t+Finsupp.single i 1 : Fin n →₀ ℕ) j < B := by
    intro j
    by_cases he : j=i
    · subst j
      simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using hi
    · simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne he,add_zero,boxedExponent_apply]
      exact Nat.mod_lt _ hB
  have hIndex : kroneckerExponent B (boxedExponent B t+Finsupp.single i 1 : Fin n →₀ ℕ)=t+B^i.val := by
    rw [kroneckerExponent_add_single,kroneckerExponent_boxed B t ht]
  have hLt : t+B^i.val < B^n := by
    rw [←hIndex]
    exact kroneckerExponent_lt B hB _ hBounds
  refine ⟨hLt,?_⟩
  apply Finsupp.ext
  apply congrFun (kroneckerExponent_injective B hB _ _
    (fun j=>by rw [boxedExponent_apply];exact Nat.mod_lt _ hB)
    hBounds ?_)
  rw [kroneckerExponent_boxed B _ hLt,hIndex]
lemma boxed_partial_derivative_coefficient {R : Type} [CommRing R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R)
    (hSupport : ∀ e∈p.support,∀ i,e i < B)
    (t : ℕ) (ht : t < B^n) (i : Fin n) :
    (MvPolynomial.pderiv i p).coeff (boxedExponent B t)=
      if boxedExponent B t i+1 < B then
        ((boxedExponent B t i+1 : ℕ) : R)*p.coeff (boxedExponent B (t+B^i.val))
      else 0 := by
  classical
  rw [MvPolynomial.coeff_pderiv]
  split_ifs with hi
  · rw [(boxedExponent_add_power B t hB ht i hi).2]
    simp only [Nat.cast_add,Nat.cast_one]
    exact mul_comm _ _
  · have hZero : p.coeff (boxedExponent B t+Finsupp.single i 1)=0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro he
      have h:=hSupport _ he i
      simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
      exact hi h
    rw [hZero,zero_mul]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_scalar_product_with_retained_oracle
    (F : Word → ℕ) (N : Word → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (formulaNodeCode x [])=(N x : ℚ)*rationalNodeValue F (source x) := by
  let f : Word → ConstantFreeRationalFormula Word:=fun x=>
    .sum (N x) (fun _=>.input (source x))
  have hUniform : UniformRationalFormulaFamily f :=
    uniform_rational_formula_sum N (fun p : Word × ℕ=>p.1)
      (fun x=>.input (source x)) hN (fst encBits encNat)
      (uniform_native_input_formula source hSource)
  have hDepth : ∀ x,(f x).depth ≤ 1:=by intro x;simp [f,ConstantFreeRationalFormula.depth]
  let mag : Word × Word → Word:=fun p=>rationalNodeMagnitude p.2
  let sign : Word × Word → Word:=fun p=>rationalNodeSign p.2
  let den : Word × Word → Word:=fun p=>rationalNodeDenominator p.2
  have hm:=native_rationalNodeMagnitude.comp (snd encBits encBits)
  have hs:=native_rationalNodeSign.comp (snd encBits encBits)
  have hd:=native_rationalNodeDenominator.comp (snd encBits encBits)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F f mag sign den 1 j c d
      hBits hHeight (fun x i=>hPositive i) hm hs hd hUniform hDepth
  refine ⟨G,C,D,?_,hGHeight,hGPos,hCarry,?_⟩
  · have hLevel : j+4+4439*1=j+4443:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have h:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at h
    rw [h]
    simp only [f,ConstantFreeRationalFormula.eval,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rfl
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma boxed_derivative_coefficient_dictionary
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (B I : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ (x : Word) (n : ℕ) (p : MvPolynomial (Fin n) ℚ) (i : Fin n),
        n ≤ x.length → 0 < B x → I x=i.val →
        (∀ e∈p.support,∀ k,e k < B x) →
        (∀ t : Fin ((B x)^n),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (boxedExponent (B x) t.val)) →
        ∀ t : Fin ((B x)^n),
          rationalNodeValue G (formulaNodeCode (frame x++t.val.bits) [])=
            (MvPolynomial.pderiv i p).coeff (boxedExponent (B x) t.val) := by
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    native_scalar_product_with_retained_oracle F (boxedDerivativeFactor B I)
      (boxedDerivativeSource coeff B I) j c d hBits hHeight hPositive
        (native_boxedDerivativeFactor B I hB hI) (native_boxedDerivativeSource coeff B I hCoeff hB hI)
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x n p i hLen hBase hIndex hSupport hCoeffs t
  let w:=frame x++t.val.bits
  have hPow : boxedDerivativePower B I w=(B x)^i.val := by
    simp only [boxedDerivativePower,w,unframe_frame_append,hIndex]
    exact boundedKroneckerPower_of_le x (B x) i.val ((Nat.le_of_lt i.isLt).trans hLen)
  have hFactor : boxedDerivativeFactor B I w=
      if boxedExponent (B x) t.val i+1 < B x then boxedExponent (B x) t.val i+1 else 0 := by
    simp only [boxedDerivativeFactor,boxedDerivativeDigit,w,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at *
    rw [hPow]
    rfl
  have hSource : boxedDerivativeSource coeff B I w=coeff (x,t.val+(B x)^i.val) := by
    simp only [boxedDerivativeSource,w,unframe_frame_append,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits]
    rw [hPow]
  change rationalNodeValue G (formulaNodeCode w [])=_
  rw [hValue,hFactor,hSource,boxed_partial_derivative_coefficient (B x) hBase p hSupport t.val t.isLt i]
  split_ifs with hDigit
  · have hBound:=(boxedExponent_add_power (B x) t.val hBase t.isLt i hDigit).1
    rw [hCoeffs ⟨t.val+(B x)^i.val,hBound⟩]
  · simp
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma partial_derivative_support_box {R σ : Type} [CommSemiring R]
    (B : ℕ) (p : MvPolynomial σ R) (i : σ)
    (hSupport : ∀ e∈p.support,∀ k,e k < B) :
    ∀ e∈(MvPolynomial.pderiv i p).support,∀ k,e k < B := by
  intro e he k
  have hNe:=MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_pderiv] at hNe
  have hCoeff : p.coeff (e+Finsupp.single i 1)≠0 := by
    intro hz
    rw [hz,zero_mul] at hNe
    exact hNe rfl
  have hBound:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) k
  exact (Nat.le_add_right (e k) ((Finsupp.single i 1) k)).trans_lt hBound
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma derivative_polynomial_evaluation_with_retained_oracle_proof
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (n B I a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (i : Fin (n x)),
        n x ≤ x.length → 0 < B x → I x=i.val →
        (∀ e∈p.support,∀ k,e k < B x) →
        (∀ t : Fin ((B x)^(n x)),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun k : Fin (n x)=>(a x : ℚ)^((B x)^k.val))
            (MvPolynomial.pderiv i p) := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hDerivative⟩:=
    boxed_derivative_coefficient_dictionary F coeff B I j c d
      hBits hHeight hPositive hCoeff hB hI
  let source : Word × ℕ → Word:=fun q=>formulaNodeCode (frame q.1++q.2.bits) []
  have hWord : ComputableTidilyInPolyTime (fun q : Word × ℕ=>frame q.1++q.2.bits)
      (encPair encBits encNat) encBits :=
    bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
  have hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits :=
    native_formulaNodeCode.comp (hWord.prod (const (encMid:=encList encNat) []))
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    kronecker_polynomial_evaluation_with_retained_oracle J source n B a (j+4443) cj dj
      hJ hJHeight hJPos hSource hn hB ha
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+4443+17766=j+22209:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 3 true++x)).trans (hJCarry x)
  · intro x p i hLen hBase hIndex hSupport hCoeffs
    have h:=hValue x (MvPolynomial.pderiv i p) hLen
      (partial_derivative_support_box (B x) p i hSupport)
    apply h
    intro t
    exact hDerivative x (n x) p i hLen hBase hIndex hSupport hCoeffs t
end APSCounting893.Main
end Component_13

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (n B I a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (i : Fin (n x)),
        n x ≤ x.length → 0 < B x → I x=i.val →
        (∀ e∈p.support,∀ k,e k < B x) →
        (∀ t : Fin ((B x)^(n x)),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun k : Fin (n x)=>(a x : ℚ)^((B x)^k.val))
            (MvPolynomial.pderiv i p) := by
  exact derivative_polynomial_evaluation_with_retained_oracle_proof F coeff n B I a j c d hBits hHeight hPositive hCoeff hn hB hI ha
