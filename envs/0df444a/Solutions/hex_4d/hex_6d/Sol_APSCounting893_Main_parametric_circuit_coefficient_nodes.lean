-- Prove2me | solution 1 for APSCounting893.Main.parametric_circuit_coefficient_nodes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T12:17:09.75982+00:00
-- url     : https://prove2.me/submissions/652a3976-e7ed-4155-82af-68e88debd015

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.ModEq
import Theorems.hex_b6.hex_ad.Thm_APSCounting893_Main_auxiliary_generator_coefficient_dictionary
import Theorems.hex_a5.hex_85.Thm_APSCounting893_Main_circuit_formal_degree_metadata
import Theorems.hex_c0.hex_ba.Thm_APSCounting893_Main_common_degree_sampled_circuit_coefficient_nodes
import Theorems.hex_fd.hex_8b.Thm_APSCounting893_Main_homogenized_perturbation_coefficient
import Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word) : Bool:=
  decide (boundedBinarySum n (fun q=>if test q then 0 else 1) x=0)
lemma native_boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime test (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (boundedAll n test) encBits encBool:=
  decide_eq' (native_boundedBinarySum n (fun q=>if test q then 0 else 1)
    hn (ht.cond (const 0) (const 1))) (const 0)
lemma boundedAll_correct (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word)
    (hn : n x ≤ x.length) : boundedAll n test x=true ↔ ∀ i : Fin (n x),test (x,i.val)=true := by
  unfold boundedAll
  rw [decide_eq_true_eq,boundedBinarySum_of_le _ _ x hn,Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro h i
    have hh:=h i
    cases hi : test (x,i.val) <;> simp only [hi,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
    omega
  · intro h i
    simp only [h i,ite_true]
end APSCounting893.Main
end Component_1

section Component_2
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
    by_cases hq : q.2.2≤q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length≤q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i≤x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def shiftedBoxDigit (B A offset : Word → ℕ) (q : Word × ℕ) : ℕ:=
  A q.1/boundedKroneckerPower (q.1,(B q.1,offset q.1+q.2))%B q.1
lemma native_shiftedBoxDigit (B A offset : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat) :
    ComputableTidilyInPolyTime (shiftedBoxDigit B A offset) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have hi:=binary_add' (ho.comp hx) (snd encBits encNat)
  exact binary_mod' (binary_div' (hA.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod ((hB.comp hx).prod hi)))) (hB.comp hx)
lemma shiftedBoxDigit_correct (B A offset : Word → ℕ) (x : Word) (i : ℕ)
    (hi : offset x+i ≤ x.length) :
    shiftedBoxDigit B A offset (x,i)=A x/(B x)^(offset x+i)%B x := by
  simp only [shiftedBoxDigit,boundedKroneckerPower_of_le x (B x) (offset x+i) hi]

def boxCoordinateMatch (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ) : Word → Bool:=
  boundedAll n (fun q=>decide (shiftedBoxDigit B A offset q=expected q))
lemma native_boxCoordinateMatch (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat)
    (he : ComputableTidilyInPolyTime expected (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boxCoordinateMatch n B A offset expected) encBits encBool:=
  native_boundedAll n _ hn (decide_eq' (native_shiftedBoxDigit B A offset hB hA ho) he)
lemma boxCoordinateMatch_correct (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length) :
    boxCoordinateMatch n B A offset expected x=true ↔
      ∀ i : Fin (n x),A x/(B x)^(offset x+i.val)%B x=expected (x,i.val) := by
  rw [boxCoordinateMatch,boundedAll_correct n _ x hn]
  apply forall_congr'
  intro i
  rw [decide_eq_true_eq,shiftedBoxDigit_correct B A offset x i.val (by have hh:=i.isLt;omega)]

def boxCoordinateSum (n B A offset : Word → ℕ) : Word → ℕ:=
  boundedBinarySum n (shiftedBoxDigit B A offset)
lemma native_boxCoordinateSum (n B A offset : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat) :
    ComputableTidilyInPolyTime (boxCoordinateSum n B A offset) encBits encNat:=
  native_boundedBinarySum n _ hn (native_shiftedBoxDigit B A offset hB hA ho)
lemma boxCoordinateSum_correct (n B A offset : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length) :
    boxCoordinateSum n B A offset x=∑ i : Fin (n x),A x/(B x)^(offset x+i.val)%B x := by
  rw [boxCoordinateSum,boundedBinarySum_of_le _ _ x hn]
  apply Finset.sum_congr rfl
  intro i hi
  exact shiftedBoxDigit_correct B A offset x i.val (by have hh:=i.isLt;omega)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def boxCoordinateVector (n B A offset : Word → ℕ) (x : Word) : Fin (n x) →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>A x/(B x)^(offset x+i.val)%B x)
def singleCoordinateExpected (I E : Word → ℕ) (q : Word × ℕ) : ℕ:=
  if q.2=I q.1 then E q.1 else 0
lemma native_singleCoordinateExpected (I E : Word → ℕ)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (singleCoordinateExpected I E) (encPair encBits encNat) encNat :=
  ite_decide (decide_eq' (snd encBits encNat) (hI.comp (fst encBits encNat)))
    (hE.comp (fst encBits encNat)) (const 0)
def boxSingleFlag (n B A offset I E : Word → ℕ) : Word → Bool:=
  boxCoordinateMatch n B A offset (singleCoordinateExpected I E)
lemma native_boxSingleFlag (n B A offset I E : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (boxSingleFlag n B A offset I E) encBits encBool:=
  native_boxCoordinateMatch n B A offset _ hn hB hA ho (native_singleCoordinateExpected I E hI hE)
lemma boxSingleFlag_correct (n B A offset I E : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length)
    (i : Fin (n x)) (hI : I x=i.val) :
    boxSingleFlag n B A offset I E x=true ↔
      Finsupp.single i (E x)=boxCoordinateVector n B A offset x := by
  classical
  rw [boxSingleFlag,boxCoordinateMatch_correct n B A offset _ x hn ho]
  constructor
  · intro h
    apply Finsupp.ext
    intro j
    have hh:=h j
    simpa only [singleCoordinateExpected,hI,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm
  · intro h j
    have hh:=congrArg (fun e : Fin (n x) →₀ ℕ=>e j) h
    simpa only [singleCoordinateExpected,hI,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm

def boxDoubleFlag (n B A offset I E J F : Word → ℕ) : Word → Bool:=
  boxCoordinateMatch n B A offset
    (fun q=>singleCoordinateExpected I E q+singleCoordinateExpected J F q)
lemma native_boxDoubleFlag (n B A offset I E J F : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hJ : ComputableTidilyInPolyTime J encBits encNat)
    (hF : ComputableTidilyInPolyTime F encBits encNat) :
    ComputableTidilyInPolyTime (boxDoubleFlag n B A offset I E J F) encBits encBool:=
  native_boxCoordinateMatch n B A offset _ hn hB hA ho
    (binary_add' (native_singleCoordinateExpected I E hI hE) (native_singleCoordinateExpected J F hJ hF))
lemma boxDoubleFlag_correct (n B A offset I E J F : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length)
    (i j : Fin (n x)) (hI : I x=i.val) (hJ : J x=j.val) :
    boxDoubleFlag n B A offset I E J F x=true ↔
      Finsupp.single i (E x)+Finsupp.single j (F x)=boxCoordinateVector n B A offset x := by
  classical
  rw [boxDoubleFlag,boxCoordinateMatch_correct n B A offset _ x hn ho]
  constructor
  · intro h
    apply Finsupp.ext
    intro k
    have hh:=h k
    simpa only [singleCoordinateExpected,hI,hJ,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.add_apply,Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm
  · intro h k
    have hh:=congrArg (fun e : Fin (n x) →₀ ℕ=>e k) h
    simpa only [singleCoordinateExpected,hI,hJ,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.add_apply,Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
structure ResultantCoefficientData where
  n : Word → ℕ
  row : Word → ℕ
  degree : Word → ℕ
  innerBase : Word → ℕ
  exponent : Word → ℕ
  outerBase : Word → ℕ
  gridPoint : Word → ℕ
  coefficient : Word → Word
  scalar : Word × ℕ → Bool × ℕ
structure ResultantCoefficientDataNative (P : ResultantCoefficientData) : Prop where
  n_native : ComputableTidilyInPolyTime P.n encBits encNat
  row_native : ComputableTidilyInPolyTime P.row encBits encNat
  degree_native : ComputableTidilyInPolyTime P.degree encBits encNat
  innerBase_native : ComputableTidilyInPolyTime P.innerBase encBits encNat
  exponent_native : ComputableTidilyInPolyTime P.exponent encBits encNat
  outerBase_native : ComputableTidilyInPolyTime P.outerBase encBits encNat
  gridPoint_native : ComputableTidilyInPolyTime P.gridPoint encBits encNat
  coefficient_native : ComputableTidilyInPolyTime P.coefficient encBits encBits
  scalar_native : ComputableTidilyInPolyTime P.scalar (encPair encBits encNat) (encPair encBool encNat)
def pullCoefficientData (P : ResultantCoefficientData) (f : Word → Word) : ResultantCoefficientData where
  n:=P.n ∘ f
  row:=P.row ∘ f
  degree:=P.degree ∘ f
  innerBase:=P.innerBase ∘ f
  exponent:=P.exponent ∘ f
  outerBase:=P.outerBase ∘ f
  gridPoint:=P.gridPoint ∘ f
  coefficient:=P.coefficient ∘ f
  scalar:=fun q=>P.scalar (f q.1,q.2)
lemma pull_coefficient_data_native (P : ResultantCoefficientData) (f : Word → Word)
    (hP : ResultantCoefficientDataNative P) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    ResultantCoefficientDataNative (pullCoefficientData P f) := by
  exact ⟨hP.n_native.comp hf,hP.row_native.comp hf,hP.degree_native.comp hf,
    hP.innerBase_native.comp hf,hP.exponent_native.comp hf,hP.outerBase_native.comp hf,
    hP.gridPoint_native.comp hf,hP.coefficient_native.comp hf,
    hP.scalar_native.comp ((hf.comp (fst encBits encNat)).prod (snd encBits encNat))⟩
def coefficientAffineCount (P : ResultantCoefficientData) (x : Word) : ℕ:=P.n x+(P.n x+1)
def coefficientHomogeneousCount (P : ResultantCoefficientData) (x : Word) : ℕ:=coefficientAffineCount P x+1
def coefficientLineIndex (P : ResultantCoefficientData) (x : Word) : ℕ:=P.row x-(P.n x+1)
lemma coefficient_affine_count_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientAffineCount P) encBits encNat:=
  binary_add' hP.n_native (binary_add' hP.n_native (const 1))
lemma coefficient_homogeneous_count_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientHomogeneousCount P) encBits encNat:=
  binary_add' (coefficient_affine_count_native P hP) (const 1)
lemma coefficient_line_index_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineIndex P) encBits encNat:=
  binary_sub' hP.row_native (binary_add' hP.n_native (const 1))
def coefficientGraphFlag (P : ResultantCoefficientData) (x : Word) : Bool:=decide (P.row x < P.n x+1)
def coefficientLastFlag (P : ResultantCoefficientData) (x : Word) : Bool:=decide (P.row x=coefficientAffineCount P x)
lemma coefficient_graph_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientGraphFlag P) encBits encBool:=
  binary_lt' hP.row_native (binary_add' hP.n_native (const 1))
lemma coefficient_last_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLastFlag P) encBits encBool:=
  decide_eq' hP.row_native (coefficient_affine_count_native P hP)
def coefficientGraphVariableFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
    (fun x=>P.n x+P.row x) (fun _=>1)
def coefficientGraphCoefficientFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxCoordinateMatch (fun x=>P.n x+1) P.innerBase P.exponent (fun x=>P.n x+1) (fun _=>0)
def coefficientLineVariableFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
    (fun x=>P.n x+coefficientLineIndex P x) (fun _=>1)
def coefficientLineProjectionFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
    (fun x=>P.n x+P.n x) (fun _=>1)
def coefficientLineDirectionFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxCoordinateMatch (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1) (fun _=>0)
def coefficientHomogenizingFlag (P : ResultantCoefficientData) (x : Word) : Bool:=
  decide (shiftedBoxDigit P.innerBase P.exponent (fun _=>0) (x,0)=
    P.degree x-boxCoordinateSum (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1) x)
def coefficientPerturbationFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
    (fun x=>P.row x+1) P.degree

def coefficientLeadingFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0) (fun _=>0) (fun _=>2)
def coefficientLinearFlag (P : ResultantCoefficientData) (J : Word → ℕ) : Word → Bool:=
  boxDoubleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
    (fun _=>0) (fun _=>1) (fun x=>P.n x+J x+1) (fun _=>1)
def coefficientQuadraticFlag (P : ResultantCoefficientData) (J : Word → ℕ) : Word → Bool:=
  boxSingleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
    (fun x=>J x+1) (fun _=>2)
lemma coefficient_graph_variable_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientGraphVariableFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (binary_add' hP.n_native hP.row_native) (const 1)
lemma coefficient_graph_coefficient_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientGraphCoefficientFlag P) encBits encBool:=
  native_boxCoordinateMatch _ _ _ _ _ (binary_add' hP.n_native (const 1)) hP.innerBase_native
    hP.exponent_native (binary_add' hP.n_native (const 1)) (const 0)
lemma coefficient_line_variable_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineVariableFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (binary_add' hP.n_native (coefficient_line_index_native P hP)) (const 1)
lemma coefficient_line_projection_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineProjectionFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (binary_add' hP.n_native hP.n_native) (const 1)
lemma coefficient_line_direction_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineDirectionFlag P) encBits encBool:=
  native_boxCoordinateMatch _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (const 0)
lemma coefficient_homogenizing_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientHomogenizingFlag P) encBits encBool := by
  have hHead:=(native_shiftedBoxDigit P.innerBase P.exponent (fun _=>0)
    hP.innerBase_native hP.exponent_native (const 0)).comp ((id' (encIn:=encBits)).prod (const 0))
  have hSum:=native_boxCoordinateSum _ _ _ _ (coefficient_affine_count_native P hP)
    hP.innerBase_native hP.exponent_native (const 1)
  exact decide_eq' hHead (binary_sub' hP.degree_native hSum)
lemma coefficient_perturbation_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientPerturbationFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (binary_add' hP.row_native (const 1)) hP.degree_native
lemma coefficient_leading_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLeadingFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (const 0) (const 2)
lemma coefficient_linear_flag_native (P : ResultantCoefficientData) (J : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hJ : ComputableTidilyInPolyTime J encBits encNat) :
    ComputableTidilyInPolyTime (coefficientLinearFlag P J) encBits encBool:=
  native_boxDoubleFlag _ _ _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (const 0) (const 1)
      (binary_add' (binary_add' hP.n_native hJ) (const 1)) (const 1)
lemma coefficient_quadratic_flag_native (P : ResultantCoefficientData) (J : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hJ : ComputableTidilyInPolyTime J encBits encNat) :
    ComputableTidilyInPolyTime (coefficientQuadraticFlag P J) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (binary_add' hJ (const 1)) (const 2)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- The outer monomial index has generator first and the four auxiliary exponents next. -/
def generatorCoefficientIndex (P : ResultantCoefficientData) (x : Word) : ℕ :=
  P.gridPoint x % P.outerBase x
def generatorCoefficientZeroFlag (P : ResultantCoefficientData) (x : Word) : Bool :=
  decide (generatorCoefficientIndex P x = 0)
def generatorAuxiliaryZeroFlag (P : ResultantCoefficientData) : Word → Bool :=
  boxCoordinateMatch (fun _ => 4) P.outerBase P.gridPoint (fun _ => 1) (fun _ => 0)
def generatorAuxiliarySingleFlag (P : ResultantCoefficientData) (J E : Word → ℕ) : Word → Bool :=
  boxSingleFlag (fun _ => 4) P.outerBase P.gridPoint (fun _ => 1) J E
def generatorCoefficientScalarData (P : ResultantCoefficientData) (b : Word → ℕ) : ResultantCoefficientData :=
  { P with scalar := fun q =>
    if generatorCoefficientIndex P q.1 < b q.1
      then P.scalar (q.1,q.2*b q.1+generatorCoefficientIndex P q.1) else (false,0) }
lemma generator_coefficient_index_native (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (generatorCoefficientIndex P) encBits encNat :=
  binary_mod' hP.gridPoint_native hP.outerBase_native
lemma generator_coefficient_zero_flag_native (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (generatorCoefficientZeroFlag P) encBits encBool :=
  decide_eq' (generator_coefficient_index_native P hP) (const 0)
lemma generator_auxiliary_zero_flag_native (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (generatorAuxiliaryZeroFlag P) encBits encBool :=
  native_boxCoordinateMatch _ _ _ _ _ (const 4) hP.outerBase_native hP.gridPoint_native (const 1) (const 0)
lemma generator_auxiliary_single_flag_native (P : ResultantCoefficientData) (J E : Word → ℕ)
    (hP : ResultantCoefficientDataNative P)
    (hJ : ComputableTidilyInPolyTime J encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (generatorAuxiliarySingleFlag P J E) encBits encBool :=
  native_boxSingleFlag _ _ _ _ _ _ (const 4) hP.outerBase_native hP.gridPoint_native (const 1) hJ hE
lemma generator_coefficient_scalar_data_native (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    ResultantCoefficientDataNative (generatorCoefficientScalarData P b) := by
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  refine ⟨hP.n_native,hP.row_native,hP.degree_native,hP.innerBase_native,hP.exponent_native,
    hP.outerBase_native,hP.gridPoint_native,hP.coefficient_native,?_⟩
  exact ite_decide
    (binary_lt' ((generator_coefficient_index_native P hP).comp hx) (hb.comp hx))
    (hP.scalar_native.comp (hx.prod
      (binary_add' (binary_mul' hi (hb.comp hx)) ((generator_coefficient_index_native P hP).comp hx))))
    (const (false,0))
end APSCounting893.Main
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
noncomputable def naturalConstantFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun _=>.one)
lemma natural_constant_formula_uniform (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (naturalConstantFormula N) :=
  uniform_rational_formula_sum N (fun q : Word × ℕ=>q.1) (fun _=>.one)
    hN (fst encBits encNat) uniform_rational_formula_one
lemma natural_constant_formula_value (N : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (naturalConstantFormula N x).eval values=(N x : ℚ) := by
  simp [naturalConstantFormula,eval]
lemma natural_constant_formula_depth (N : Word → ℕ) (x : Word) :
    (naturalConstantFormula N x).depth ≤ 1 := by
  simp [naturalConstantFormula,ConstantFreeRationalFormula.depth]
end APSCounting893.Main
end Component_13

section Component_14
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def signedNativeConstantFormula (sign : Word → Bool) (mag : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word:=
  if sign x then .neg (naturalConstantFormula mag x) else naturalConstantFormula mag x
lemma signed_native_constant_formula_uniform (sign : Word → Bool) (mag : Word → ℕ)
    (hs : ComputableTidilyInPolyTime sign encBits encBool)
    (hm : ComputableTidilyInPolyTime mag encBits encNat) :
    UniformRationalFormulaFamily (signedNativeConstantFormula sign mag) :=
  uniform_rational_formula_native_conditional sign hs _ _
    (uniform_rational_formula_neg _ (natural_constant_formula_uniform mag hm))
    (natural_constant_formula_uniform mag hm)
lemma signed_native_constant_formula_value (sign : Word → Bool) (mag : Word → ℕ)
    (x : Word) (v : Word → ℚ) :
    (signedNativeConstantFormula sign mag x).eval v=
      if sign x then -(mag x : ℚ) else (mag x : ℚ) := by
  unfold signedNativeConstantFormula
  split_ifs <;> simp only [eval,natural_constant_formula_value]
lemma signed_native_constant_formula_depth (sign : Word → Bool) (mag : Word → ℕ) (x : Word) :
    (signedNativeConstantFormula sign mag x).depth ≤ 2 := by
  unfold signedNativeConstantFormula
  split_ifs
  · exact Nat.add_le_add_right (natural_constant_formula_depth mag x) 1
  · exact (natural_constant_formula_depth mag x).trans (by omega)
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def maskedRationalFormula (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) : ConstantFreeRationalFormula Word:=
  if flag x then f x else naturalConstantFormula (fun _=>0) x
lemma masked_rational_formula_uniform (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (hf : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (maskedRationalFormula flag f) :=
  uniform_rational_formula_native_conditional flag hFlag _ _ hf
    (natural_constant_formula_uniform (fun _=>0) (const 0))
lemma masked_rational_formula_value (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) (v : Word → ℚ) :
    (maskedRationalFormula flag f x).eval v=if flag x then (f x).eval v else 0 := by
  unfold maskedRationalFormula
  split_ifs <;> simp only [natural_constant_formula_value,Nat.cast_zero]
lemma masked_rational_formula_depth (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word) (D : ℕ) (hD : 1 ≤ D)
    (hf : ∀ x,(f x).depth ≤ D) (x : Word) :
    (maskedRationalFormula flag f x).depth ≤ D := by
  unfold maskedRationalFormula
  split_ifs
  · exact hf x
  · exact (natural_constant_formula_depth _ _).trans hD
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def binaryRationalBranch
    (f g : Word → ConstantFreeRationalFormula Word) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z)
noncomputable def binaryRationalFormula (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  if prod then .prod 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
  else .sum 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
lemma binary_rational_formula_uniform (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (binaryRationalFormula prod f g) := by
  have hb:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hF ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hG ComputableTidilyInPolyTime.unframe)
  have hb' : UniformRationalFormulaFamily (binaryRationalBranch f g) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z))
    simpa only [decide_eq_true_eq] using hb
  cases prod
  · exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
  · exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
lemma binary_rational_branch_zero (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,0))=f x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,ite_true]
lemma binary_rational_branch_one (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,1))=g x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
lemma binary_rational_formula_add_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula false f g x).eval v=(f x).eval v+(g x).eval v := by
  simp only [binaryRationalFormula,Bool.false_eq_true,ite_false,eval,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_mul_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula true f g x).eval v=(f x).eval v*(g x).eval v := by
  simp only [binaryRationalFormula,ite_true,eval,Fin.prod_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_depth (prod : Bool) (f g : Word → ConstantFreeRationalFormula Word)
    (D : ℕ) (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth ≤ D) (x : Word) :
    (binaryRationalFormula prod f g x).depth ≤ D+1 := by
  have hBranch : ∀ z,(binaryRationalBranch f g z).depth ≤ D := by
    intro z
    dsimp only [binaryRationalBranch]
    split_ifs
    · exact hf _
    · exact hg _
  have hh : Finset.univ.sup (fun i : Fin 2=>
      (binaryRationalBranch f g (differenceIndexWord (x,i.val))).depth)+1 ≤ D+1 :=
    Nat.add_le_add_right (Finset.sup_le (fun i hi=>hBranch _)) 1
  cases prod <;> exact hh
end APSCounting893.Main
end Component_16

section Component_17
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
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def coefficientSubtractFormula (f g : Word → ConstantFreeRationalFormula Word) :
    Word → ConstantFreeRationalFormula Word:=binaryRationalFormula false f (fun x=>.neg (g x))
lemma coefficient_subtract_formula_uniform (f g : Word → ConstantFreeRationalFormula Word)
    (hf : UniformRationalFormulaFamily f) (hg : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (coefficientSubtractFormula f g):=
  binary_rational_formula_uniform false _ _ hf (uniform_rational_formula_neg _ hg)
lemma coefficient_subtract_formula_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (coefficientSubtractFormula f g x).eval v=(f x).eval v-(g x).eval v := by
  simp only [coefficientSubtractFormula,binary_rational_formula_add_value,eval,sub_eq_add_neg]
noncomputable def coefficientScalarFormula (P : ResultantCoefficientData) (I : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word:=
  signedNativeConstantFormula (fun x=>(P.scalar (x,I x)).1) (fun x=>(P.scalar (x,I x)).2)
lemma coefficient_scalar_formula_uniform (P : ResultantCoefficientData) (I : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hI : ComputableTidilyInPolyTime I encBits encNat) :
    UniformRationalFormulaFamily (coefficientScalarFormula P I) := by
  have hValue:=hP.scalar_native.comp ((id' (encIn:=encBits)).prod hI)
  exact signed_native_constant_formula_uniform _ _ hValue.fst' hValue.snd'
def coefficientTermIndex (z : Word) : ℕ:=ofBits (dropFrame z)
lemma coefficient_term_index_native : ComputableTidilyInPolyTime coefficientTermIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def generatorConstantMask (P : ResultantCoefficientData)
    (f : Word → ConstantFreeRationalFormula Word) : Word → ConstantFreeRationalFormula Word :=
  maskedRationalFormula (generatorAuxiliaryZeroFlag P)
    (maskedRationalFormula (generatorCoefficientZeroFlag P) f)
noncomputable def generatorOneAt (P : ResultantCoefficientData) (J E : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  maskedRationalFormula (generatorAuxiliarySingleFlag P J E)
    (maskedRationalFormula (generatorCoefficientZeroFlag P) (fun _ => .one))
noncomputable def generatorGraphFormula (P : ResultantCoefficientData) :
    Word → ConstantFreeRationalFormula Word :=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientGraphVariableFlag P) (generatorConstantMask P (fun _ => .one)))
    (maskedRationalFormula (coefficientGraphCoefficientFlag P)
      (generatorConstantMask P (fun x => .input (P.coefficient x))))
noncomputable def generatorLineFirstFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientLineVariableFlag P) (generatorConstantMask P (fun _ => .one)))
    (maskedRationalFormula (coefficientLineProjectionFlag P)
      (maskedRationalFormula (generatorAuxiliaryZeroFlag P)
        (coefficientScalarFormula (generatorCoefficientScalarData P b) (coefficientLineIndex P))))
noncomputable def generatorLineDirectionFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  maskedRationalFormula (coefficientLineDirectionFlag P)
    (maskedRationalFormula (generatorAuxiliarySingleFlag P (fun _ => 2) (fun _ => 1))
      (coefficientScalarFormula (generatorCoefficientScalarData P b)
        (fun x => P.n x+coefficientLineIndex P x)))
noncomputable def generatorLineFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  coefficientSubtractFormula (generatorLineFirstFormula P b) (generatorLineDirectionFormula P b)
noncomputable def generatorAffineFormula (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  if coefficientGraphFlag P x then generatorGraphFormula P x else generatorLineFormula P b x
noncomputable def generatorPerturbedFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false (maskedRationalFormula (coefficientHomogenizingFlag P) (generatorAffineFormula P b))
    (maskedRationalFormula (coefficientPerturbationFlag P) (generatorOneAt P (fun _ => 0) (fun _ => 1)))
noncomputable def generatorLeadingFormula (P : ResultantCoefficientData) :
    Word → ConstantFreeRationalFormula Word :=
  maskedRationalFormula (coefficientLeadingFlag P) (generatorOneAt P (fun _ => 3) (fun _ => 1))
noncomputable def generatorLinearBranch (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  let Q := pullCoefficientData P unframe
  maskedRationalFormula (coefficientLinearFlag Q coefficientTermIndex)
    (maskedRationalFormula (generatorAuxiliaryZeroFlag Q)
      (coefficientScalarFormula (generatorCoefficientScalarData Q (b ∘ unframe))
        (fun z => Q.n z+Q.n z+coefficientTermIndex z)))
noncomputable def generatorQuadraticBranch (P : ResultantCoefficientData) :
    Word → ConstantFreeRationalFormula Word :=
  let Q := pullCoefficientData P unframe
  maskedRationalFormula (coefficientQuadraticFlag Q coefficientTermIndex)
    (generatorOneAt Q (fun _ => 1) (fun z => coefficientTermIndex z+1))
noncomputable def generatorLinearSum (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  .sum (P.n x+1) (fun j => generatorLinearBranch P b (differenceIndexWord (x,j.val)))
noncomputable def generatorQuadraticSum (P : ResultantCoefficientData)
    (x : Word) : ConstantFreeRationalFormula Word :=
  .sum (coefficientAffineCount P x) (fun j => generatorQuadraticBranch P (differenceIndexWord (x,j.val)))
noncomputable def generatorSeparatingFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false (coefficientSubtractFormula (generatorLeadingFormula P) (generatorLinearSum P b))
    (generatorQuadraticSum P)
noncomputable def generatorResultantCoefficientFormula (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  if coefficientLastFlag P x then generatorSeparatingFormula P b x else generatorPerturbedFormula P b x

lemma generator_constant_mask_uniform (P : ResultantCoefficientData) (f : Word → ConstantFreeRationalFormula Word)
    (hP : ResultantCoefficientDataNative P) (hf : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (generatorConstantMask P f) :=
  masked_rational_formula_uniform _ _ (generator_auxiliary_zero_flag_native P hP)
    (masked_rational_formula_uniform _ _ (generator_coefficient_zero_flag_native P hP) hf)
lemma generator_one_at_uniform (P : ResultantCoefficientData) (J E : Word → ℕ)
    (hP : ResultantCoefficientDataNative P)
    (hJ : ComputableTidilyInPolyTime J encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    UniformRationalFormulaFamily (generatorOneAt P J E) :=
  masked_rational_formula_uniform _ _ (generator_auxiliary_single_flag_native P J E hP hJ hE)
    (masked_rational_formula_uniform _ _ (generator_coefficient_zero_flag_native P hP) uniform_rational_formula_one)
lemma generator_graph_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (generatorGraphFormula P) :=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_graph_variable_flag_native P hP)
      (generator_constant_mask_uniform P _ hP uniform_rational_formula_one))
    (masked_rational_formula_uniform _ _ (coefficient_graph_coefficient_flag_native P hP)
      (generator_constant_mask_uniform P _ hP (uniform_native_input_formula P.coefficient hP.coefficient_native)))
lemma generator_line_first_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorLineFirstFormula P b) :=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_line_variable_flag_native P hP)
      (generator_constant_mask_uniform P _ hP uniform_rational_formula_one))
    (masked_rational_formula_uniform _ _ (coefficient_line_projection_flag_native P hP)
      (masked_rational_formula_uniform _ _ (generator_auxiliary_zero_flag_native P hP)
        (coefficient_scalar_formula_uniform _ _ (generator_coefficient_scalar_data_native P b hP hb)
          (coefficient_line_index_native P hP))))
lemma generator_line_direction_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorLineDirectionFormula P b) :=
  masked_rational_formula_uniform _ _ (coefficient_line_direction_flag_native P hP)
    (masked_rational_formula_uniform _ _
      (generator_auxiliary_single_flag_native P _ _ hP (const 2) (const 1))
      (coefficient_scalar_formula_uniform _ _ (generator_coefficient_scalar_data_native P b hP hb)
        (binary_add' hP.n_native (coefficient_line_index_native P hP))))
lemma generator_line_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorLineFormula P b) :=
  coefficient_subtract_formula_uniform _ _ (generator_line_first_formula_uniform P b hP hb)
    (generator_line_direction_formula_uniform P b hP hb)
lemma generator_affine_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorAffineFormula P b) :=
  uniform_rational_formula_native_conditional _ (coefficient_graph_flag_native P hP) _ _
    (generator_graph_formula_uniform P hP) (generator_line_formula_uniform P b hP hb)
lemma generator_perturbed_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorPerturbedFormula P b) :=
  binary_rational_formula_uniform false _ _
    (masked_rational_formula_uniform _ _ (coefficient_homogenizing_flag_native P hP)
      (generator_affine_formula_uniform P b hP hb))
    (masked_rational_formula_uniform _ _ (coefficient_perturbation_flag_native P hP)
      (generator_one_at_uniform P _ _ hP (const 0) (const 1)))
lemma generator_leading_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (generatorLeadingFormula P) :=
  masked_rational_formula_uniform _ _ (coefficient_leading_flag_native P hP)
    (generator_one_at_uniform P _ _ hP (const 3) (const 1))
lemma generator_linear_branch_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorLinearBranch P b) := by
  let Q := pullCoefficientData P unframe
  have hQ := pull_coefficient_data_native P unframe hP ComputableTidilyInPolyTime.unframe
  exact masked_rational_formula_uniform _ _ (coefficient_linear_flag_native Q _ hQ coefficient_term_index_native)
    (masked_rational_formula_uniform _ _ (generator_auxiliary_zero_flag_native Q hQ)
      (coefficient_scalar_formula_uniform _ _
        (generator_coefficient_scalar_data_native Q _ hQ (hb.comp ComputableTidilyInPolyTime.unframe))
        (binary_add' (binary_add' hQ.n_native hQ.n_native) coefficient_term_index_native)))
lemma generator_quadratic_branch_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (generatorQuadraticBranch P) := by
  let Q := pullCoefficientData P unframe
  have hQ := pull_coefficient_data_native P unframe hP ComputableTidilyInPolyTime.unframe
  exact masked_rational_formula_uniform _ _ (coefficient_quadratic_flag_native Q _ hQ coefficient_term_index_native)
    (generator_one_at_uniform Q _ _ hQ (const 1) (binary_add' coefficient_term_index_native (const 1)))
lemma generator_linear_sum_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorLinearSum P b) :=
  uniform_rational_formula_sum (fun x => P.n x+1) differenceIndexWord (generatorLinearBranch P b)
    (binary_add' hP.n_native (const 1)) native_differenceIndexWord (generator_linear_branch_uniform P b hP hb)
lemma generator_quadratic_sum_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (generatorQuadraticSum P) :=
  uniform_rational_formula_sum (coefficientAffineCount P) differenceIndexWord (generatorQuadraticBranch P)
    (coefficient_affine_count_native P hP) native_differenceIndexWord (generator_quadratic_branch_uniform P hP)
lemma generator_separating_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorSeparatingFormula P b) :=
  binary_rational_formula_uniform false _ _
    (coefficient_subtract_formula_uniform _ _ (generator_leading_formula_uniform P hP)
      (generator_linear_sum_uniform P b hP hb))
    (generator_quadratic_sum_uniform P hP)
lemma generator_resultant_coefficient_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (generatorResultantCoefficientFormula P b) :=
  uniform_rational_formula_native_conditional _ (coefficient_last_flag_native P hP) _ _
    (generator_separating_formula_uniform P b hP hb) (generator_perturbed_formula_uniform P b hP hb)
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open ConstantFreeRationalFormula
lemma coefficient_subtract_formula_depth (f g : Word → ConstantFreeRationalFormula Word) (D : ℕ)
    (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth+1 ≤ D) (x : Word) :
    (coefficientSubtractFormula f g x).depth ≤ D+1 :=
  binary_rational_formula_depth false f (fun z=>.neg (g z)) D hf hg x
lemma masked_one_formula_depth (flag : Word → Bool) (x : Word) :
    (maskedRationalFormula flag (fun _=>.one) x).depth ≤ 1 :=
  masked_rational_formula_depth _ _ 1 le_rfl (fun _=>by simp [depth]) x
lemma masked_input_formula_depth (flag : Word → Bool) (source : Word → Word) (x : Word) :
    (maskedRationalFormula flag (fun z=>.input (source z)) x).depth ≤ 1 :=
  masked_rational_formula_depth _ _ 1 le_rfl (fun _=>by simp [depth]) x
lemma coefficient_scalar_formula_depth (P : ResultantCoefficientData) (I : Word → ℕ) (x : Word) :
    (coefficientScalarFormula P I x).depth ≤ 2 :=
  signed_native_constant_formula_depth _ _ x
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open ConstantFreeRationalFormula
lemma generator_constant_mask_depth (P : ResultantCoefficientData)
    (f : Word → ConstantFreeRationalFormula Word) (D : ℕ) (hD : 1 ≤ D)
    (hf : ∀ x,(f x).depth ≤ D) (x : Word) :
    (generatorConstantMask P f x).depth ≤ D :=
  masked_rational_formula_depth _ _ D hD
    (masked_rational_formula_depth _ _ D hD hf) x
lemma generator_one_at_depth (P : ResultantCoefficientData) (J E : Word → ℕ) (x : Word) :
    (generatorOneAt P J E x).depth ≤ 1 :=
  masked_rational_formula_depth _ _ 1 le_rfl
    (fun z => masked_one_formula_depth _ z) x
lemma generator_graph_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (generatorGraphFormula P x).depth ≤ 3 :=
  coefficient_subtract_formula_depth _ _ 2
    (fun z => (masked_rational_formula_depth _ _ 1 le_rfl
      (generator_constant_mask_depth P _ 1 le_rfl (fun _ => by simp [depth])) z).trans (by omega))
    (fun z => Nat.add_le_add_right
      (masked_rational_formula_depth _ _ 1 le_rfl
        (generator_constant_mask_depth P _ 1 le_rfl (fun _ => by simp [depth])) z) 1) x
lemma generator_line_first_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorLineFirstFormula P b x).depth ≤ 4 :=
  coefficient_subtract_formula_depth _ _ 3
    (fun z => (masked_rational_formula_depth _ _ 1 le_rfl
      (generator_constant_mask_depth P _ 1 le_rfl (fun _ => by simp [depth])) z).trans (by omega))
    (fun z => Nat.add_le_add_right (masked_rational_formula_depth _ _ 2 (by omega)
      (masked_rational_formula_depth _ _ 2 (by omega) (coefficient_scalar_formula_depth _ _)) z) 1) x
lemma generator_line_direction_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorLineDirectionFormula P b x).depth ≤ 2 :=
  masked_rational_formula_depth _ _ 2 (by omega)
    (masked_rational_formula_depth _ _ 2 (by omega) (coefficient_scalar_formula_depth _ _)) x
lemma generator_line_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorLineFormula P b x).depth ≤ 5 :=
  coefficient_subtract_formula_depth _ _ 4 (generator_line_first_formula_depth P b)
    (fun z => (Nat.add_le_add_right (generator_line_direction_formula_depth P b z) 1).trans (by omega)) x
lemma generator_affine_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorAffineFormula P b x).depth ≤ 5 := by
  unfold generatorAffineFormula
  split_ifs
  · exact (generator_graph_formula_depth P x).trans (by omega)
  · exact generator_line_formula_depth P b x
lemma generator_perturbed_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorPerturbedFormula P b x).depth ≤ 6 :=
  binary_rational_formula_depth false _ _ 5
    (masked_rational_formula_depth _ _ 5 (by omega) (generator_affine_formula_depth P b))
    (fun z => (masked_rational_formula_depth _ _ 1 le_rfl (generator_one_at_depth P _ _) z).trans (by omega)) x
lemma generator_leading_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (generatorLeadingFormula P x).depth ≤ 1 :=
  masked_rational_formula_depth _ _ 1 le_rfl (generator_one_at_depth P _ _) x
lemma generator_linear_branch_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorLinearBranch P b x).depth ≤ 2 :=
  masked_rational_formula_depth _ _ 2 (by omega)
    (masked_rational_formula_depth _ _ 2 (by omega) (coefficient_scalar_formula_depth _ _)) x
lemma generator_quadratic_branch_depth (P : ResultantCoefficientData) (x : Word) :
    (generatorQuadraticBranch P x).depth ≤ 1 :=
  masked_rational_formula_depth _ _ 1 le_rfl (generator_one_at_depth _ _ _) x
lemma generator_linear_sum_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorLinearSum P b x).depth ≤ 3 := by
  change Finset.univ.sup (fun j : Fin (P.n x+1) =>
    (generatorLinearBranch P b (differenceIndexWord (x,j.val))).depth)+1 ≤ 3
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _ => generator_linear_branch_depth P b _)) 1
lemma generator_quadratic_sum_depth (P : ResultantCoefficientData) (x : Word) :
    (generatorQuadraticSum P x).depth ≤ 2 := by
  change Finset.univ.sup (fun j : Fin (coefficientAffineCount P x) =>
    (generatorQuadraticBranch P (differenceIndexWord (x,j.val))).depth)+1 ≤ 2
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _ => generator_quadratic_branch_depth P _)) 1
lemma generator_separating_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorSeparatingFormula P b x).depth ≤ 6 :=
  binary_rational_formula_depth false _ _ 5
    (coefficient_subtract_formula_depth _ _ 4
      (fun z => (generator_leading_formula_depth P z).trans (by omega))
      (fun z => Nat.add_le_add_right (generator_linear_sum_depth P b z) 1))
    (fun z => (generator_quadratic_sum_depth P z).trans (by omega)) x
lemma generator_resultant_coefficient_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (generatorResultantCoefficientFormula P b x).depth ≤ 6 := by
  unfold generatorResultantCoefficientFormula
  split_ifs
  · exact generator_separating_formula_depth P b x
  · exact generator_perturbed_formula_depth P b x
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def parametricGeneratorGraphFormula (P : ResultantCoefficientData) :
    Word → ConstantFreeRationalFormula Word :=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientGraphVariableFlag P) (generatorConstantMask P (fun _ => .one)))
    (maskedRationalFormula (coefficientGraphCoefficientFlag P)
      (maskedRationalFormula (generatorAuxiliaryZeroFlag P) (fun x => .input (P.coefficient x))))
noncomputable def parametricGeneratorAffineFormula (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  if coefficientGraphFlag P x then parametricGeneratorGraphFormula P x else generatorLineFormula P b x
noncomputable def parametricGeneratorPerturbedFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false
    (maskedRationalFormula (coefficientHomogenizingFlag P) (parametricGeneratorAffineFormula P b))
    (maskedRationalFormula (coefficientPerturbationFlag P) (generatorOneAt P (fun _ => 0) (fun _ => 1)))
noncomputable def parametricGeneratorResultantCoefficientFormula (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  if coefficientLastFlag P x then generatorSeparatingFormula P b x else parametricGeneratorPerturbedFormula P b x
lemma parametric_generator_graph_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (parametricGeneratorGraphFormula P) :=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_graph_variable_flag_native P hP)
      (generator_constant_mask_uniform P _ hP uniform_rational_formula_one))
    (masked_rational_formula_uniform _ _ (coefficient_graph_coefficient_flag_native P hP)
      (masked_rational_formula_uniform _ _ (generator_auxiliary_zero_flag_native P hP)
        (uniform_native_input_formula P.coefficient hP.coefficient_native)))
lemma parametric_generator_affine_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (parametricGeneratorAffineFormula P b) :=
  uniform_rational_formula_native_conditional _ (coefficient_graph_flag_native P hP) _ _
    (parametric_generator_graph_formula_uniform P hP) (generator_line_formula_uniform P b hP hb)
lemma parametric_generator_perturbed_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (parametricGeneratorPerturbedFormula P b) :=
  binary_rational_formula_uniform false _ _
    (masked_rational_formula_uniform _ _ (coefficient_homogenizing_flag_native P hP)
      (parametric_generator_affine_formula_uniform P b hP hb))
    (masked_rational_formula_uniform _ _ (coefficient_perturbation_flag_native P hP)
      (generator_one_at_uniform P _ _ hP (const 0) (const 1)))
lemma parametric_generator_resultant_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (parametricGeneratorResultantCoefficientFormula P b) :=
  uniform_rational_formula_native_conditional _ (coefficient_last_flag_native P hP) _ _
    (generator_separating_formula_uniform P b hP hb) (parametric_generator_perturbed_formula_uniform P b hP hb)
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open ConstantFreeRationalFormula
lemma parametric_generator_graph_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (parametricGeneratorGraphFormula P x).depth≤3 :=
  coefficient_subtract_formula_depth _ _ 2
    (fun z => (masked_rational_formula_depth _ _ 1 le_rfl
      (generator_constant_mask_depth P _ 1 le_rfl (fun _ => by simp [depth])) z).trans (by omega))
    (fun z => Nat.add_le_add_right (masked_rational_formula_depth _ _ 1 le_rfl
      (fun w => masked_input_formula_depth _ _ w) z) 1) x
lemma parametric_generator_affine_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (parametricGeneratorAffineFormula P b x).depth≤5 := by
  unfold parametricGeneratorAffineFormula
  split_ifs
  · exact (parametric_generator_graph_formula_depth P x).trans (by omega)
  · exact generator_line_formula_depth P b x
lemma parametric_generator_perturbed_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (parametricGeneratorPerturbedFormula P b x).depth≤6 :=
  binary_rational_formula_depth false _ _ 5
    (masked_rational_formula_depth _ _ 5 (by omega) (parametric_generator_affine_formula_depth P b))
    (fun z => (masked_rational_formula_depth _ _ 1 le_rfl (generator_one_at_depth P _ _) z).trans (by omega)) x
lemma parametric_generator_resultant_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) :
    (parametricGeneratorResultantCoefficientFormula P b x).depth≤6 := by
  unfold parametricGeneratorResultantCoefficientFormula
  split_ifs
  · exact generator_separating_formula_depth P b x
  · exact parametric_generator_perturbed_formula_depth P b x
end APSCounting893.Main
end Component_23

section Component_24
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
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma parametric_generator_coefficient_formula_evaluation (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P)
    (hb : ComputableTidilyInPolyTime b encBits encNat) (F : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hPositive : RationalNodeDenominatorsPositive F) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[])) =
        (parametricGeneratorResultantCoefficientFormula P b x).eval (rationalNodeValue F) := by
  have hMag := native_rationalNodeMagnitude.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hSign := native_rationalNodeSign.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hDen := native_rationalNodeDenominator.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  obtain ⟨G,C,E,hGBits,hGHeight,hGPositive,hRetain,hValue⟩ :=
    uniform_rational_formula_with_retained_oracle F (parametricGeneratorResultantCoefficientFormula P b)
      (fun q => rationalNodeMagnitude q.2) (fun q => rationalNodeSign q.2)
      (fun q => rationalNodeDenominator q.2) 6 j c d hBits hHeight
      (fun _ i => hPositive i) hMag hSign hDen
      (parametric_generator_resultant_formula_uniform P b hP hb)
      (parametric_generator_resultant_formula_depth P b)
  refine ⟨G,C,E,hGBits,hGHeight,hGPositive,?_⟩
  intro x
  exact hValue x
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedBoxDigitList (n B t : Word → ℕ) (x : Word) : List ℕ:=
  (List.range (min (n x) x.length)).map
    (fun i=>t x/boundedKroneckerPower (x,(B x,i))%B x)
lemma native_boundedBoxDigitList (n B t : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ComputableTidilyInPolyTime (boundedBoxDigitList n B t) encBits (encList encNat) := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat:=by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,if_pos hx,min_eq_left hx]
    · simp only [Function.comp_apply,if_neg hx,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  have hx:=fst encBits encNat
  have hi:=snd encBits encNat
  have hDigit:=binary_mod' (binary_div' (ht.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod ((hB.comp hx).prod hi)))) (hB.comp hx)
  exact mapWithInput (native_bounded_sum_range.comp hUnary) hDigit
lemma boundedBoxDigitList_correct (n B t : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    boundedBoxDigitList n B t x=List.ofFn (fun i : Fin (n x)=>t x/(B x)^i.val%B x) := by
  unfold boundedBoxDigitList
  rw [min_eq_left hn]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [boundedKroneckerPower_of_le x (B x) i (by omega)]
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev CircuitCoefficientSourceQuery:=Word × (ℕ × ℕ)
def coefficientSourceWorkWord (q : CircuitCoefficientSourceQuery) : Word:=
  frame (frame q.1++q.2.1.bits)++q.2.2.bits
def coefficientSourceRoot (w : Word) : Word:=unframe (unframe w)
def coefficientSourceRow (w : Word) : ℕ:=ofBits (dropFrame (unframe w))
def coefficientSourceIndex (w : Word) : ℕ:=ofBits (dropFrame w)
lemma native_coefficientSourceWorkWord : ComputableTidilyInPolyTime coefficientSourceWorkWord
    (encPair encBits (encPair encNat encNat)) encBits := by
  have hq:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hFirst:=bitsAppend ((bitsFrame encBits).comp hq.fst') (natBits.comp hq.snd'.fst')
  exact bitsAppend ((bitsFrame encBits).comp hFirst) (natBits.comp hq.snd'.snd')
lemma native_coefficientSourceRoot : ComputableTidilyInPolyTime coefficientSourceRoot encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
lemma native_coefficientSourceRow : ComputableTidilyInPolyTime coefficientSourceRow encBits encNat:=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_coefficientSourceIndex : ComputableTidilyInPolyTime coefficientSourceIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame

lemma native_circuit_coefficient_source (n B : Word → ℕ) (code : Word → Word)
    (wire : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hCode : ComputableTidilyInPolyTime code encBits encBits)
    (hWire : ComputableTidilyInPolyTime wire (encPair encBits encNat) encNat) :
    ∃ source : CircuitCoefficientSourceQuery → Word,
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (k t : ℕ),n x ≤ x.length →
        source (x,(k,t))=frame (code x++(wire (x,k)).bits)++
          encodeList encodeNat (List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x)) := by
  let nw : Word → ℕ:=fun w=>n (coefficientSourceRoot w)
  let Bw : Word → ℕ:=fun w=>B (coefficientSourceRoot w)
  let values : Word → List ℕ:=boundedBoxDigitList nw Bw coefficientSourceIndex
  let output : Word → Word:=fun w=>
    frame (code (coefficientSourceRoot w)++(wire (coefficientSourceRoot w,coefficientSourceRow w)).bits)++
      encodeList encodeNat (values w)
  have hValues : ComputableTidilyInPolyTime values encBits (encList encNat):=
    native_boundedBoxDigitList nw Bw coefficientSourceIndex
      (hn.comp native_coefficientSourceRoot) (hB.comp native_coefficientSourceRoot) native_coefficientSourceIndex
  have hOutput : ComputableTidilyInPolyTime output encBits encBits:=
    bitsAppend ((bitsFrame encBits).comp (bitsAppend (hCode.comp native_coefficientSourceRoot)
      (natBits.comp (hWire.comp (native_coefficientSourceRoot.prod native_coefficientSourceRow)))))
      ((native_encodeList encNat encodeNat native_encodeNat).comp hValues)
  refine ⟨fun q=>output (coefficientSourceWorkWord q),hOutput.comp native_coefficientSourceWorkWord,?_⟩
  intro x k t hLength
  let w:=coefficientSourceWorkWord (x,(k,t))
  have hRoot : coefficientSourceRoot w=x:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRoot,unframe_frame_append]
  have hRow : coefficientSourceRow w=k:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRow,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  have hIndex : coefficientSourceIndex w=t:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceIndex,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits]
  have hWorkLength : x.length ≤ w.length:=by
    simp only [w,coefficientSourceWorkWord,List.length_append,length_frame]
    omega
  have hDigits:=boundedBoxDigitList_correct nw Bw coefficientSourceIndex w (by
    change n (coefficientSourceRoot w) ≤ w.length
    rw [hRoot]
    exact hLength.trans hWorkLength)
  have hValuesCorrect : values w=List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x) := by
    dsimp only [nw,Bw] at hDigits
    rw [hRoot,hIndex] at hDigits
    exact hDigits
  change output w=_
  dsimp only [output]
  rw [hRoot,hRow,hValuesCorrect]
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def generatorQueryRoot (w : Word) : Word := coefficientSourceRoot (unframe w)
def generatorQueryRow (w : Word) : ℕ := coefficientSourceRow (unframe w)
def generatorQueryInnerIndex (w : Word) : ℕ := coefficientSourceIndex (unframe w)
def generatorQueryOuterIndex (w : Word) : ℕ := ofBits (dropFrame w)
def generatorCoefficientQueryData (n bound boxBase : Word → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ) : ResultantCoefficientData where
  n := n ∘ generatorQueryRoot
  row := generatorQueryRow
  degree := fun w => if generatorQueryRow w < n (generatorQueryRoot w)+(n (generatorQueryRoot w)+1)
    then bound (generatorQueryRoot w) else 2
  innerBase := fun w => bound (generatorQueryRoot w)+2
  exponent := generatorQueryInnerIndex
  outerBase := boxBase ∘ generatorQueryRoot
  gridPoint := generatorQueryOuterIndex
  coefficient := fun w => source (generatorQueryRoot w,
    (generatorQueryRow w,generatorQueryInnerIndex w/(bound (generatorQueryRoot w)+2)))
  scalar := fun q => scalar (generatorQueryRoot q.1,q.2)
lemma native_generator_query_root : ComputableTidilyInPolyTime generatorQueryRoot encBits encBits :=
  native_coefficientSourceRoot.comp ComputableTidilyInPolyTime.unframe
lemma native_generator_query_row : ComputableTidilyInPolyTime generatorQueryRow encBits encNat :=
  native_coefficientSourceRow.comp ComputableTidilyInPolyTime.unframe
lemma native_generator_query_inner_index : ComputableTidilyInPolyTime generatorQueryInnerIndex encBits encNat :=
  native_coefficientSourceIndex.comp ComputableTidilyInPolyTime.unframe
lemma native_generator_query_outer_index : ComputableTidilyInPolyTime generatorQueryOuterIndex encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma generator_coefficient_query_data_native (n bound boxBase : Word → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hBound : ComputableTidilyInPolyTime bound encBits encNat)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits)
    (hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat)) :
    ResultantCoefficientDataNative (generatorCoefficientQueryData n bound boxBase source scalar) := by
  have hN := hn.comp native_generator_query_root
  have hD := hBound.comp native_generator_query_root
  have hB := binary_add' hD (const 2)
  refine ⟨hN,native_generator_query_row,?_,hB,native_generator_query_inner_index,
    hBox.comp native_generator_query_root,native_generator_query_outer_index,?_,?_⟩
  · exact ite_decide
      (binary_lt' native_generator_query_row (binary_add' hN (binary_add' hN (const 1)))) hD (const 2)
  · exact hSource.comp (native_generator_query_root.prod
      (native_generator_query_row.prod (binary_div' native_generator_query_inner_index hB)))
  · exact hScalar.comp ((native_generator_query_root.comp (fst encBits encNat)).prod (snd encBits encNat))

def generatorCoefficientWorkWord (q : Word × (ℕ × (ℕ × ℕ))) : Word :=
  frame (coefficientSourceWorkWord (q.1,(q.2.1,q.2.2.1)))++q.2.2.2.bits
lemma native_generator_coefficient_work_word : ComputableTidilyInPolyTime generatorCoefficientWorkWord
    (encPair encBits (encPair encNat (encPair encNat encNat))) encBits := by
  have hq := id' (encIn:=encPair encBits (encPair encNat (encPair encNat encNat)))
  have hInner := native_coefficientSourceWorkWord.comp (hq.fst'.prod (hq.snd'.fst'.prod hq.snd'.snd'.fst'))
  exact bitsAppend ((bitsFrame encBits).comp hInner) (natBits.comp hq.snd'.snd'.snd')
lemma generator_coefficient_work_word_fields (x : Word) (i t v : ℕ) :
    generatorQueryRoot (generatorCoefficientWorkWord (x,(i,(t,v)))) = x ∧
    generatorQueryRow (generatorCoefficientWorkWord (x,(i,(t,v)))) = i ∧
    generatorQueryInnerIndex (generatorCoefficientWorkWord (x,(i,(t,v)))) = t ∧
    generatorQueryOuterIndex (generatorCoefficientWorkWord (x,(i,(t,v)))) = v := by
  simp only [generatorQueryRoot,generatorQueryRow,generatorQueryInnerIndex,generatorQueryOuterIndex,
    generatorCoefficientWorkWord,coefficientSourceWorkWord,coefficientSourceRoot,coefficientSourceRow,
    coefficientSourceIndex,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,and_self]
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
noncomputable def coefficientSignedValue (P : ResultantCoefficientData) (x : Word) (i : ℕ) : ℚ:=
  if (P.scalar (x,i)).1 then -((P.scalar (x,i)).2 : ℚ) else ((P.scalar (x,i)).2 : ℚ)
lemma coefficient_scalar_formula_value (P : ResultantCoefficientData) (I : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (coefficientScalarFormula P I x).eval v=coefficientSignedValue P x (I x) :=
  signed_native_constant_formula_value _ _ x v
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def generatorParameterPolynomial (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j : ℕ) : Polynomial ℚ :=
  ∑ i : Fin (b x),Polynomial.monomial i.val (coefficientSignedValue P x (j*b x+i.val))
lemma generator_parameter_polynomial_coeff (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j r : ℕ) :
    (generatorParameterPolynomial P b x j).coeff r =
      if r < b x then coefficientSignedValue P x (j*b x+r) else 0 := by
  classical
  simp only [generatorParameterPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  by_cases hr : r < b x
  · rw [if_pos hr]
    let ir : Fin (b x) := ⟨r,hr⟩
    rw [Finset.sum_eq_single ir]
    · simp [ir]
    · intro i hi hne
      have hv : i.val ≠ r := fun h => hne (Fin.ext h)
      simp [hv,Ne.symm hv]
    · simp
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro i hi
    have hv : i.val ≠ r := by intro h;have := i.isLt;omega
    simp [hv,Ne.symm hv]
lemma generator_scalar_value_eq_parameter_coeff (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j : ℕ) :
    coefficientSignedValue (generatorCoefficientScalarData P b) x j =
      (generatorParameterPolynomial P b x j).coeff (generatorCoefficientIndex P x) := by
  rw [generator_parameter_polynomial_coeff]
  by_cases hr : generatorCoefficientIndex P x < b x <;>
    simp [coefficientSignedValue,generatorCoefficientScalarData,hr]
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- A binary bound for all implicit monomial coefficient arrays. -/
def parametricParameterBlock (n base : Word → ℕ) (w : Word) : ℕ :=
  boundedKroneckerPower (w,(base w,3*n w+1))+1
/-- Implicit coefficients; the exponentially long arrays are never constructed. -/
def parametricVirtualScalar (n base : Word → ℕ) (q : Word × ℕ) : Bool × ℕ :=
  (false,if q.2%parametricParameterBlock n base q.1=
    boundedKroneckerPower (q.1,(base q.1,q.2/parametricParameterBlock n base q.1+1)) then 1 else 0)
lemma native_parametric_parameter_block (n base : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hb : ComputableTidilyInPolyTime base encBits encNat) :
    ComputableTidilyInPolyTime (parametricParameterBlock n base) encBits encNat := by
  have hPower := native_boundedKroneckerPower.comp
    ((id' (encIn:=encBits)).prod (hb.prod (binary_add' (binary_mul' (const 3) hn) (const 1))))
  exact binary_add' hPower (const 1)
lemma native_parametric_virtual_scalar (n base : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hb : ComputableTidilyInPolyTime base encBits encNat) :
    ComputableTidilyInPolyTime (parametricVirtualScalar n base)
      (encPair encBits encNat) (encPair encBool encNat) := by
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  have hBlock := (native_parametric_parameter_block n base hn hb).comp hx
  have hPower := native_boundedKroneckerPower.comp
    (hx.prod ((hb.comp hx).prod (binary_add' (binary_div' hi hBlock) (const 1))))
  have hCoeff := ite_decide (encB:=encNat) (decide_eq' (binary_mod' hi hBlock) hPower) (const 1) (const 0)
  exact (const false).prod hCoeff
lemma parametric_parameter_block_value (n base : Word → ℕ) (w : Word) (r B : ℕ)
    (hn : n w=r) (hBase : base w=B) (hLength : 3*r+1≤w.length) :
    parametricParameterBlock n base w=B^(3*r+1)+1 := by
  simp only [parametricParameterBlock,hn,hBase,boundedKroneckerPower_of_le w B (3*r+1) hLength]
lemma parametric_virtual_scalar_coefficient (n base : Word → ℕ) (w : Word) (r B j e : ℕ)
    (hn : n w=r) (hBase : base w=B) (hLength : 3*r+1≤w.length)
    (hj : j≤3*r) (he : e<B^(3*r+1)+1) :
    parametricVirtualScalar n base (w,j*(B^(3*r+1)+1)+e)=
      (false,if e=B^(j+1) then 1 else 0) := by
  have hBlock := parametric_parameter_block_value n base w r B hn hBase hLength
  have hBlockPos : 0<B^(3*r+1)+1 := by omega
  have hDiv : (j*(B^(3*r+1)+1)+e)/(B^(3*r+1)+1)=j := by
    rw [Nat.mul_comm j (B^(3*r+1)+1),Nat.mul_add_div hBlockPos]
    simp [Nat.div_eq_of_lt he]
  have hMod : (j*(B^(3*r+1)+1)+e)%(B^(3*r+1)+1)=e := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt he]
  simp only [parametricVirtualScalar,hBlock,hDiv,hMod,hBase,
    boundedKroneckerPower_of_le w B (j+1) (by omega)]
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- The original circuit has the parameter as its first variable. -/
def parametricOriginalCoefficientIndex (n bound : Word → ℕ) (P : ResultantCoefficientData) (w : Word) : ℕ :=
  let base := bound (generatorQueryRoot w)+2
  let parameter := generatorCoefficientIndex P w
  if parameter<base then
    (generatorQueryInnerIndex w % boundedKroneckerPower (w,(base,n (generatorQueryRoot w)+1)))/base*base+parameter
  else bound (generatorQueryRoot w)+1
lemma native_parametric_original_coefficient_index (n bound : Word → ℕ)
    (P : ResultantCoefficientData) (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hD : ComputableTidilyInPolyTime bound encBits encNat) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (parametricOriginalCoefficientIndex n bound P) encBits encNat := by
  have hBase := binary_add' (hD.comp native_generator_query_root) (const 2)
  have hIndex := generator_coefficient_index_native P hP
  have hPow := native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod
    (hBase.prod (binary_add' (hn.comp native_generator_query_root) (const 1))))
  exact ite_decide (binary_lt' hIndex hBase)
    (binary_add' (binary_mul' (binary_div' (binary_mod' native_generator_query_inner_index hPow) hBase) hBase) hIndex)
    (binary_add' (hD.comp native_generator_query_root) (const 1))
/-- Drop the unused generator digit of a six-variable resultant query. -/
def parametricGeneratorQueryData (n bound boxBase parameterBase : Word → ℕ)
    (source : Word × (ℕ × ℕ) → Word) : ResultantCoefficientData :=
  let P := generatorCoefficientQueryData n bound boxBase source (fun _ => (false,0))
  let Q := {P with gridPoint := fun w => generatorQueryOuterIndex w/boxBase (generatorQueryRoot w)}
  {Q with
    coefficient := (fun w => source (generatorQueryRoot w,
      (generatorQueryRow w,parametricOriginalCoefficientIndex n bound Q w)))
    scalar := parametricVirtualScalar (n ∘ generatorQueryRoot) (parameterBase ∘ generatorQueryRoot)}
lemma parametric_generator_query_data_native (n bound boxBase parameterBase : Word → ℕ)
    (source : Word × (ℕ × ℕ) → Word)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hD : ComputableTidilyInPolyTime bound encBits encNat)
    (hB : ComputableTidilyInPolyTime boxBase encBits encNat)
    (hParameter : ComputableTidilyInPolyTime parameterBase encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits) :
    ResultantCoefficientDataNative (parametricGeneratorQueryData n bound boxBase parameterBase source) := by
  let P := generatorCoefficientQueryData n bound boxBase source (fun _ => (false,0))
  have hP : ResultantCoefficientDataNative P :=
    generator_coefficient_query_data_native n bound boxBase source (fun _ => (false,0))
      hn hD hB hSource (const (false,0))
  let Q : ResultantCoefficientData := {P with gridPoint := fun w => generatorQueryOuterIndex w/boxBase (generatorQueryRoot w)}
  have hQ : ResultantCoefficientDataNative Q :=
    {hP with gridPoint_native := binary_div' native_generator_query_outer_index (hB.comp native_generator_query_root)}
  refine ⟨hQ.n_native,hQ.row_native,hQ.degree_native,hQ.innerBase_native,hQ.exponent_native,
    hQ.outerBase_native,hQ.gridPoint_native,?_,?_⟩
  · exact hSource.comp (native_generator_query_root.prod (native_generator_query_row.prod
      (native_parametric_original_coefficient_index n bound Q hn hD hQ)))
  · exact native_parametric_virtual_scalar (n ∘ generatorQueryRoot) (parameterBase ∘ generatorQueryRoot)
      (hn.comp native_generator_query_root) (hParameter.comp native_generator_query_root)
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finsupp_map_succ_eq_cons_zero {n : ℕ} (e : Fin n →₀ ℕ) :
    e.mapDomain Fin.succ=e.cons 0 := by
  classical
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Finsupp.mapDomain_of_notMem_range e 0 (by
      rintro ⟨j,hj⟩
      exact Fin.succ_ne_zero j hj)]
    simp
  · rw [Finsupp.mapDomain_apply (Fin.succ_injective n)]
    simp
lemma dummy_polynomial_coefficient {R : Type} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ) (r : ℕ) :
    (MvPolynomial.rename Fin.succ p).coeff (e.cons r)=if r=0 then p.coeff e else 0 := by
  classical
  by_cases hr : r=0
  · subst r
    rw [if_pos rfl,←finsupp_map_succ_eq_cons_zero]
    exact MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective n) p e
  · rw [if_neg hr]
    apply MvPolynomial.coeff_rename_eq_zero
    intro f hf
    have hZero := Finsupp.mapDomain_of_notMem_range (f:=Fin.succ) f 0 (by
      rintro ⟨j,hj⟩
      exact Fin.succ_ne_zero j hj)
    have h := congrArg (fun a : Fin (n+1) →₀ ℕ => a 0) hf
    rw [hZero] at h
    have hR : 0=r := by simpa only [Finsupp.cons_zero] using h
    exact False.elim (hr hR.symm)
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def dummyParametricGeneratorFormula (P : ResultantCoefficientData) (b : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  maskedRationalFormula (fun w => decide (generatorQueryOuterIndex w%P.outerBase w=0))
    (parametricGeneratorResultantCoefficientFormula P b)
lemma dummy_parametric_generator_formula_uniform (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    UniformRationalFormulaFamily (dummyParametricGeneratorFormula P b) :=
  masked_rational_formula_uniform _ _
    (decide_eq' (binary_mod' native_generator_query_outer_index hP.outerBase_native) (const 0))
    (parametric_generator_resultant_formula_uniform P b hP hb)
lemma dummy_parametric_generator_formula_depth (P : ResultantCoefficientData) (b : Word → ℕ) (w : Word) :
    (dummyParametricGeneratorFormula P b w).depth≤6 :=
  masked_rational_formula_depth _ _ 6 (by omega) (parametric_generator_resultant_formula_depth P b) w
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma dummy_parametric_generator_formula_evaluation (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P)
    (hb : ComputableTidilyInPolyTime b encBits encNat) (F : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hPositive : RationalNodeDenominatorsPositive F) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[])) =
        (dummyParametricGeneratorFormula P b x).eval (rationalNodeValue F) := by
  have hMag := native_rationalNodeMagnitude.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hSign := native_rationalNodeSign.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hDen := native_rationalNodeDenominator.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  obtain ⟨G,C,E,hGBits,hGHeight,hGPositive,hRetain,hValue⟩ :=
    uniform_rational_formula_with_retained_oracle F (dummyParametricGeneratorFormula P b)
      (fun q => rationalNodeMagnitude q.2) (fun q => rationalNodeSign q.2)
      (fun q => rationalNodeDenominator q.2) 6 j c d hBits hHeight
      (fun _ i => hPositive i) hMag hSign hDen
      (dummy_parametric_generator_formula_uniform P b hP hb)
      (dummy_parametric_generator_formula_depth P b)
  refine ⟨G,C,E,hGBits,hGHeight,hGPositive,?_⟩
  intro x
  exact hValue x
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
instance coefficient_homogeneous_count_neZero (P : ResultantCoefficientData) (x : Word) :
    NeZero (coefficientHomogeneousCount P x) := ⟨by
  dsimp only [coefficientHomogeneousCount]
  omega⟩
instance coefficient_affine_count_neZero (P : ResultantCoefficientData) (x : Word) :
    NeZero (coefficientAffineCount P x) := ⟨by
  dsimp only [coefficientAffineCount]
  omega⟩
noncomputable def coefficientHomogeneousVector (P : ResultantCoefficientData) (x : Word) :
    Fin (coefficientHomogeneousCount P x) →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>P.exponent x/(P.innerBase x)^i.val%P.innerBase x)
noncomputable def coefficientAffineVector (P : ResultantCoefficientData) (x : Word) :
    Fin (coefficientAffineCount P x) →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>coefficientHomogeneousVector P x i.succ)
noncomputable def coefficientOriginalVector (P : ResultantCoefficientData) (x : Word) : Fin (P.n x) →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>coefficientAffineVector P x (i.castAdd (P.n x+1)))
lemma coefficient_homogeneous_vector_eq (P : ResultantCoefficientData) (x : Word) :
    boxCoordinateVector (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0) x=
      coefficientHomogeneousVector P x := by
  classical
  ext i
  simp only [boxCoordinateVector,coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,zero_add]
lemma coefficient_affine_vector_eq (P : ResultantCoefficientData) (x : Word) :
    boxCoordinateVector (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1) x=
      coefficientAffineVector P x := by
  classical
  ext i
  simp only [boxCoordinateVector,coefficientAffineVector,coefficientHomogeneousVector,
    Finsupp.coe_equivFunOnFinite_symm,Fin.val_succ,Nat.add_comm]
lemma coefficient_coordinate_caps (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientAffineCount P x ≤ x.length ∧ 1+coefficientAffineCount P x ≤ x.length ∧
      P.n x+1 ≤ x.length ∧ P.n x+1+(P.n x+1) ≤ x.length := by
  dsimp only [coefficientHomogeneousCount,coefficientAffineCount] at hLen ⊢
  omega
lemma coefficient_graph_variable_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (j : Fin (P.n x+1)) (hRow : P.row x=j.val) :
    coefficientGraphVariableFlag P x=true ↔
      Finsupp.single (j.natAdd (P.n x)) 1=coefficientAffineVector P x := by
  have hCaps:=coefficient_coordinate_caps P x hLen
  simpa only [coefficientGraphVariableFlag,coefficient_affine_vector_eq] using
    boxSingleFlag_correct (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
      (fun w=>P.n w+P.row w) (fun _=>1) x hCaps.1 hCaps.2.1 (j.natAdd (P.n x))
      (by simp only [Fin.val_natAdd,hRow])
lemma coefficient_line_variable_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (j : Fin (P.n x))
    (hRow : P.row x=P.n x+1+j.val) :
    coefficientLineVariableFlag P x=true ↔
      Finsupp.single (j.castSucc.natAdd (P.n x)) 1=coefficientAffineVector P x := by
  have hCaps:=coefficient_coordinate_caps P x hLen
  have hIndex : coefficientLineIndex P x=j.val:=by
    unfold coefficientLineIndex
    rw [hRow]
    omega
  simpa only [coefficientLineVariableFlag,coefficient_affine_vector_eq] using
    boxSingleFlag_correct (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
      (fun w=>P.n w+coefficientLineIndex P w) (fun _=>1) x hCaps.1 hCaps.2.1
      (j.castSucc.natAdd (P.n x)) (by simp only [Fin.val_natAdd,Fin.val_castSucc,hIndex])
lemma coefficient_line_projection_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientLineProjectionFlag P x=true ↔
      Finsupp.single ((Fin.last (P.n x)).natAdd (P.n x)) 1=coefficientAffineVector P x := by
  have hCaps:=coefficient_coordinate_caps P x hLen
  simpa only [coefficientLineProjectionFlag,coefficient_affine_vector_eq] using
    boxSingleFlag_correct (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
      (fun w=>P.n w+P.n w) (fun _=>1) x hCaps.1 hCaps.2.1
      ((Fin.last (P.n x)).natAdd (P.n x)) (by simp only [Fin.val_natAdd,Fin.val_last])
lemma coefficient_line_direction_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientLineDirectionFlag P x=true ↔ 0=coefficientAffineVector P x := by
  classical
  have hCaps:=coefficient_coordinate_caps P x hLen
  rw [coefficientLineDirectionFlag,boxCoordinateMatch_correct _ _ _ _ _ x hCaps.1 hCaps.2.1]
  constructor
  · intro h
    apply Finsupp.ext
    intro i
    have hh:=h i
    simpa only [coefficientAffineVector,coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,
      Fin.val_succ,Finsupp.zero_apply,Nat.add_comm] using hh.symm
  · intro h i
    have hh:=congrArg (fun e : Fin (coefficientAffineCount P x) →₀ ℕ=>e i) h
    simpa only [coefficientAffineVector,coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,
      Fin.val_succ,Finsupp.zero_apply,Nat.add_comm] using hh.symm
lemma coefficient_graph_coefficient_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientGraphCoefficientFlag P x=true ↔
      ∀ j : Fin (P.n x+1),coefficientAffineVector P x (j.natAdd (P.n x))=0 := by
  have hCaps:=coefficient_coordinate_caps P x hLen
  simpa only [coefficientGraphCoefficientFlag,coefficientAffineVector,coefficientHomogeneousVector,
    Finsupp.coe_equivFunOnFinite_symm,Fin.val_succ,Fin.val_natAdd,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    boxCoordinateMatch_correct (fun w=>P.n w+1) P.innerBase P.exponent (fun w=>P.n w+1)
      (fun _=>0) x hCaps.2.2.1 hCaps.2.2.2
lemma coefficient_homogenizing_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientHomogenizingFlag P x=true ↔ coefficientHomogeneousVector P x 0=
      P.degree x-(coefficientAffineVector P x).sum (fun _ k=>k) := by
  have hCaps:=coefficient_coordinate_caps P x hLen
  rw [coefficientHomogenizingFlag,decide_eq_true_eq,
    shiftedBoxDigit_correct P.innerBase P.exponent (fun _=>0) x 0 (by omega),
    boxCoordinateSum_correct (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1) x hCaps.1 hCaps.2.1]
  rw [Finsupp.sum_fintype (coefficientAffineVector P x) (fun _ (k : ℕ)=>k) (fun _=>rfl)]
  simp only [coefficientHomogeneousVector,coefficientAffineVector,Finsupp.coe_equivFunOnFinite_symm,
    Fin.val_zero,Fin.val_succ,zero_add,Nat.add_comm]
lemma coefficient_perturbation_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length)
    (i : Fin (coefficientAffineCount P x)) (hRow : P.row x=i.val) :
    coefficientPerturbationFlag P x=true ↔
      Finsupp.single i.succ (P.degree x)=coefficientHomogeneousVector P x := by
  simpa only [coefficientPerturbationFlag,coefficient_homogeneous_vector_eq] using
    boxSingleFlag_correct (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
      (fun w=>P.row w+1) P.degree x hLen (by omega) i.succ (by simp only [Fin.val_succ,hRow])
lemma coefficient_leading_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientLeadingFlag P x=true ↔ Finsupp.single 0 2=coefficientHomogeneousVector P x := by
  simpa only [coefficientLeadingFlag,coefficient_homogeneous_vector_eq] using
    boxSingleFlag_correct (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
      (fun _=>0) (fun _=>2) x hLen (by omega) 0 rfl
lemma boxCoordinateMatch_nat_correct (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length) :
    boxCoordinateMatch n B A offset expected x=true ↔
      ∀ i : ℕ,i<n x → A x/(B x)^(offset x+i)%B x=expected (x,i) := by
  rw [boxCoordinateMatch_correct n B A offset expected x hn ho]
  constructor
  · intro h i hi
    exact h ⟨i,hi⟩
  · intro h i
    exact h i.val i.isLt
lemma coefficient_indexed_linear_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (j : Fin (P.n x+1)) :
    coefficientLinearFlag (pullCoefficientData P unframe) coefficientTermIndex (differenceIndexWord (x,j.val))=true ↔
      Finsupp.single 0 1+Finsupp.single (j.natAdd (P.n x)).succ 1=coefficientHomogeneousVector P x := by
  classical
  have hWord : x.length ≤ (differenceIndexWord (x,j.val)).length := by
    simp only [differenceIndexWord,List.length_append,length_frame]
    omega
  have hCount : coefficientHomogeneousCount (pullCoefficientData P unframe) (differenceIndexWord (x,j.val))=
      coefficientHomogeneousCount P x := by
    simp only [coefficientHomogeneousCount,coefficientAffineCount,pullCoefficientData,Function.comp_apply,
      differenceIndexWord,unframe_frame_append]
  rw [coefficientLinearFlag,boxDoubleFlag,boxCoordinateMatch_nat_correct _ _ _ _ _ _
    (by rw [hCount];exact hLen.trans hWord) (by rw [zero_add,hCount];exact hLen.trans hWord)]
  simp only [coefficientHomogeneousCount,coefficientAffineCount,pullCoefficientData,Function.comp_apply,
    coefficientTermIndex,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,singleCoordinateExpected,zero_add]
  constructor
  · intro h
    apply Finsupp.ext
    intro i
    have hh:=h i.val i.isLt
    simp only [coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,Finsupp.add_apply,
      Finsupp.single_apply,Fin.ext_iff,Fin.val_zero,Fin.val_succ,Fin.val_natAdd,eq_comm]
    exact hh.symm
  · intro h i hi
    have hh:=congrArg (fun a : Fin (coefficientHomogeneousCount P x) →₀ ℕ=>a ⟨i,hi⟩) h
    simpa only [coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,Finsupp.add_apply,
      Finsupp.single_apply,Fin.ext_iff,Fin.val_zero,Fin.val_succ,Fin.val_natAdd,eq_comm] using hh.symm
lemma coefficient_indexed_quadratic_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (j : Fin (coefficientAffineCount P x)) :
    coefficientQuadraticFlag (pullCoefficientData P unframe) coefficientTermIndex (differenceIndexWord (x,j.val))=true ↔
      Finsupp.single j.succ 2=coefficientHomogeneousVector P x := by
  classical
  have hWord : x.length ≤ (differenceIndexWord (x,j.val)).length := by
    simp only [differenceIndexWord,List.length_append,length_frame]
    omega
  have hCount : coefficientHomogeneousCount (pullCoefficientData P unframe) (differenceIndexWord (x,j.val))=
      coefficientHomogeneousCount P x := by
    simp only [coefficientHomogeneousCount,coefficientAffineCount,pullCoefficientData,Function.comp_apply,
      differenceIndexWord,unframe_frame_append]
  rw [coefficientQuadraticFlag,boxSingleFlag,boxCoordinateMatch_nat_correct _ _ _ _ _ _
    (by rw [hCount];exact hLen.trans hWord) (by rw [zero_add,hCount];exact hLen.trans hWord)]
  simp only [coefficientHomogeneousCount,coefficientAffineCount,pullCoefficientData,Function.comp_apply,
    coefficientTermIndex,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,singleCoordinateExpected,zero_add]
  constructor
  · intro h
    apply Finsupp.ext
    intro i
    have hh:=h i.val i.isLt
    simp only [coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply,Fin.ext_iff,Fin.val_succ,eq_comm]
    exact hh.symm
  · intro h i hi
    have hh:=congrArg (fun a : Fin (coefficientHomogeneousCount P x) →₀ ℕ=>a ⟨i,hi⟩) h
    simpa only [coefficientHomogeneousVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply,Fin.ext_iff,Fin.val_succ,eq_comm] using hh.symm
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def generatorAuxiliaryVector (P : ResultantCoefficientData) (x : Word) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => P.gridPoint x/(P.outerBase x)^(1+i.val)%P.outerBase x)
lemma generator_coefficient_zero_flag_correct (P : ResultantCoefficientData) (x : Word) :
    generatorCoefficientZeroFlag P x = true ↔ generatorCoefficientIndex P x = 0 := by
  simp only [generatorCoefficientZeroFlag,decide_eq_true_eq]
lemma generator_auxiliary_vector_eq (P : ResultantCoefficientData) (x : Word) :
    boxCoordinateVector (fun _ => 4) P.outerBase P.gridPoint (fun _ => 1) x =
      generatorAuxiliaryVector P x := rfl
lemma generator_auxiliary_zero_flag_correct (P : ResultantCoefficientData) (x : Word)
    (hLength : 5 ≤ x.length) :
    generatorAuxiliaryZeroFlag P x = true ↔ generatorAuxiliaryVector P x = 0 := by
  classical
  rw [generatorAuxiliaryZeroFlag,boxCoordinateMatch_correct _ _ _ _ _ x (by omega) (by omega)]
  constructor
  · intro h
    ext i
    exact h i
  · intro h i
    have hi := congrArg (fun e : Fin 4 →₀ ℕ => e i) h
    simpa only [generatorAuxiliaryVector,Finsupp.coe_equivFunOnFinite_symm,Finsupp.zero_apply] using hi
lemma generator_auxiliary_single_flag_correct (P : ResultantCoefficientData) (J E : Word → ℕ)
    (x : Word) (hLength : 5 ≤ x.length) (j : Fin 4) (hJ : J x = j.val) :
    generatorAuxiliarySingleFlag P J E x = true ↔
      Finsupp.single j (E x) = generatorAuxiliaryVector P x := by
  simpa only [generatorAuxiliarySingleFlag,generator_auxiliary_vector_eq] using
    boxSingleFlag_correct (fun _ => 4) P.outerBase P.gridPoint (fun _ => 1) J E x
      (by omega) (by omega) j hJ
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma dummy_parametric_formula_semantics (P : ResultantCoefficientData) (b : Word → ℕ)
    (w : Word) (values : Word → ℚ) (p : MvPolynomial (Fin 5) ℚ)
    (hGrid : P.gridPoint w=generatorQueryOuterIndex w/P.outerBase w)
    (hValue : (parametricGeneratorResultantCoefficientFormula P b w).eval values=
      p.coeff ((generatorAuxiliaryVector P w).cons (generatorCoefficientIndex P w))) :
    (dummyParametricGeneratorFormula P b w).eval values=
      (MvPolynomial.rename Fin.succ p).coeff (Finsupp.equivFunOnFinite.symm
        (fun i : Fin 6 => generatorQueryOuterIndex w/(P.outerBase w)^i.val%P.outerBase w)) := by
  classical
  let e := (generatorAuxiliaryVector P w).cons (generatorCoefficientIndex P w)
  have hVector : e.cons (generatorQueryOuterIndex w%P.outerBase w)=
      Finsupp.equivFunOnFinite.symm
        (fun i : Fin 6 => generatorQueryOuterIndex w/(P.outerBase w)^i.val%P.outerBase w) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun a => ?_) j
      · change P.gridPoint w%P.outerBase w=generatorQueryOuterIndex w/(P.outerBase w)^1%P.outerBase w
        simp only [hGrid,pow_one]
      · change P.gridPoint w/(P.outerBase w)^(1+a.val)%P.outerBase w=
          generatorQueryOuterIndex w/(P.outerBase w)^(a.val+1+1)%P.outerBase w
        rw [hGrid,Nat.div_div_eq_div_mul]
        congr 2
        rw [Nat.add_comm 1 a.val,←pow_succ']
  rw [←hVector,dummy_polynomial_coefficient]
  rw [dummyParametricGeneratorFormula,masked_rational_formula_value,hValue]
  simp only [decide_eq_true_eq]
  rfl
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
lemma generator_constant_mask_value (P : ResultantCoefficientData)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) (hLength : 5 ≤ x.length)
    (v : Word → ℚ) :
    (generatorConstantMask P f x).eval v =
      if generatorAuxiliaryVector P x = 0 ∧ generatorCoefficientIndex P x = 0
        then (f x).eval v else 0 := by
  simp only [generatorConstantMask,masked_rational_formula_value,
    generator_auxiliary_zero_flag_correct P x hLength,generator_coefficient_zero_flag_correct,ite_and]
lemma generator_one_at_value (P : ResultantCoefficientData) (J E : Word → ℕ)
    (x : Word) (hLength : 5 ≤ x.length) (j : Fin 4) (hJ : J x = j.val) (v : Word → ℚ) :
    (generatorOneAt P J E x).eval v =
      if Finsupp.single j (E x) = generatorAuxiliaryVector P x ∧ generatorCoefficientIndex P x = 0
        then 1 else 0 := by
  simp only [generatorOneAt,masked_rational_formula_value,
    generator_auxiliary_single_flag_correct P J E x hLength j hJ,
    generator_coefficient_zero_flag_correct,eval,ite_and]
lemma generator_graph_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (j : Fin (P.n x+1)) (hRow : P.row x = j.val) :
    (generatorGraphFormula P x).eval v =
      (if Finsupp.single (j.natAdd (P.n x)) 1 = coefficientAffineVector P x ∧
          generatorAuxiliaryVector P x = 0 ∧ generatorCoefficientIndex P x = 0 then 1 else 0) -
      (if (∀ k : Fin (P.n x+1),coefficientAffineVector P x (k.natAdd (P.n x)) = 0) ∧
          generatorAuxiliaryVector P x = 0 ∧ generatorCoefficientIndex P x = 0
        then v (P.coefficient x) else 0) := by
  simp only [generatorGraphFormula,coefficient_subtract_formula_value,masked_rational_formula_value,
    generator_constant_mask_value P _ x hAux,eval,
    coefficient_graph_variable_flag_correct P x hLen j hRow,
    coefficient_graph_coefficient_flag_correct P x hLen,ite_and]
lemma generator_line_value_correct (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (j : Fin (P.n x)) (hRow : P.row x = P.n x+1+j.val) :
    (generatorLineFormula P b x).eval v =
      (if Finsupp.single (j.castSucc.natAdd (P.n x)) 1 = coefficientAffineVector P x ∧
          generatorAuxiliaryVector P x = 0 ∧ generatorCoefficientIndex P x = 0 then 1 else 0) -
      (if Finsupp.single ((Fin.last (P.n x)).natAdd (P.n x)) 1 = coefficientAffineVector P x ∧
          generatorAuxiliaryVector P x = 0 then
        (generatorParameterPolynomial P b x j.val).coeff (generatorCoefficientIndex P x) else 0) -
      (if 0 = coefficientAffineVector P x ∧ Finsupp.single 2 1 = generatorAuxiliaryVector P x then
        (generatorParameterPolynomial P b x (P.n x+j.val)).coeff (generatorCoefficientIndex P x) else 0) := by
  have hIndex : coefficientLineIndex P x = j.val := by
    unfold coefficientLineIndex
    rw [hRow]
    omega
  simp only [generatorLineFormula,generatorLineFirstFormula,generatorLineDirectionFormula,
    coefficient_subtract_formula_value,masked_rational_formula_value,
    generator_constant_mask_value P _ x hAux,eval,
    coefficient_scalar_formula_value,generator_scalar_value_eq_parameter_coeff,
    coefficient_line_variable_flag_correct P x hLen j hRow,
    coefficient_line_projection_flag_correct P x hLen,
    coefficient_line_direction_flag_correct P x hLen,
    generator_auxiliary_zero_flag_correct P x hAux,
    generator_auxiliary_single_flag_correct P (fun _ => 2) (fun _ => 1) x hAux 2 rfl,hIndex,ite_and]
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
lemma parametric_generator_graph_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x≤x.length) (hAux : 5≤x.length)
    (j : Fin (P.n x+1)) (hRow : P.row x=j.val) :
    (parametricGeneratorGraphFormula P x).eval v=
      (if Finsupp.single (j.natAdd (P.n x)) 1=coefficientAffineVector P x ∧
          generatorAuxiliaryVector P x=0 ∧ generatorCoefficientIndex P x=0 then 1 else 0)-
      (if (∀ k : Fin (P.n x+1),coefficientAffineVector P x (k.natAdd (P.n x))=0) ∧
          generatorAuxiliaryVector P x=0 then v (P.coefficient x) else 0) := by
  simp only [parametricGeneratorGraphFormula,coefficient_subtract_formula_value,masked_rational_formula_value,
    generator_constant_mask_value P _ x hAux,eval,
    coefficient_graph_variable_flag_correct P x hLen j hRow,
    coefficient_graph_coefficient_flag_correct P x hLen,
    generator_auxiliary_zero_flag_correct P x hAux,ite_and]
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main


lemma equationWithAux_eq_auxiliaryEquation (F : RawMap) (c alpha : Fin F.n → ℂ)
    (i : Fin (F.n+(F.n+1))) : equationWithAux F c alpha i=auxiliaryEquation F.F c alpha i := by
  unfold equationWithAux affineLineEquations auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F.F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma castAddExponent_eq_iff {n m : ℕ} (a : Fin (n+m) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ i,e i=a (i.castAdd m)) :
    e.mapDomain (fun i=>i.castAdd m)=a ↔ ∀ j : Fin m,a (j.natAdd n)=0 := by
  classical
  have hOutside (j : Fin m) : (e.mapDomain (fun i=>i.castAdd m)) (j.natAdd n)=0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i,h⟩
    have hh:=congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
    omega
  constructor
  · intro h j
    rw [←h,hOutside]
  · intro h
    apply Finsupp.ext
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [Finsupp.mapDomain_apply (Fin.castAdd_injective n m) e j,he]
    · rw [hOutside,h]
lemma renamedPolynomial_coefficient_lookup {K : Type} [CommRing K] {n m : ℕ}
    (p : MvPolynomial (Fin n) K) (a : Fin (n+m) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ i,e i=a (i.castAdd m)) :
    (MvPolynomial.rename (fun i=>i.castAdd m) p).coeff a=
      if ∀ j : Fin m,a (j.natAdd n)=0 then p.coeff e else 0 := by
  classical
  by_cases h : ∀ j : Fin m,a (j.natAdd n)=0
  · rw [if_pos h,←(castAddExponent_eq_iff a e he).mpr h]
    exact MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective n m) p e
  · rw [if_neg h]
    apply MvPolynomial.coeff_rename_eq_zero
    intro f hf
    have hfe : f=e := by
      apply Finsupp.ext
      intro i
      have hh:=congrArg (fun v : Fin (n+m) →₀ ℕ=>v (i.castAdd m)) hf
      rw [Finsupp.mapDomain_apply (Fin.castAdd_injective n m) f i] at hh
      exact hh.trans (he i).symm
    subst f
    exact (h ((castAddExponent_eq_iff a e he).mp hf)).elim
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma auxiliaryEquation_coefficient_lookup {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) (a : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ j,e j=a (j.castAdd (n+1))) :
    (auxiliaryEquation F c alpha i).coeff a=
      Fin.addCases
        (fun j : Fin (n+1)=>
          (if Finsupp.single (j.natAdd n) 1=a then 1 else 0)-
          (if ∀ k : Fin (n+1),a (k.natAdd n)=0 then MvPolynomial.C ((F j).coeff e) else 0))
        (fun j : Fin n=>
          (if Finsupp.single (j.castSucc.natAdd n) 1=a then 1 else 0)-
          (if Finsupp.single ((Fin.last n).natAdd n) 1=a then MvPolynomial.C (c j) else 0)-
          (if 0=a then MvPolynomial.C (alpha j)*MvPolynomial.X 2 else 0))
        (Fin.cast (Nat.add_comm _ _) i) := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases (fun j=>?_) (fun j=>?_) j
  · simp only [Fin.addCases_left,MvPolynomial.coeff_sub]
    rw [renamedPolynomial_coefficient_lookup _ a e he,MvPolynomial.coeff_map]
    simp only [MvPolynomial.coeff_X]
  · simp only [Fin.addCases_right,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X,MvPolynomial.coeff_C]
    simp only [mul_ite,mul_one,mul_zero]

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma auxiliary_perturbed_symbolic_coefficient {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (d : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1)))
    (a : Fin (n+(n+1)+1) →₀ ℕ) (b : Fin (n+(n+1)) →₀ ℕ)
    (e : Fin n →₀ ℕ) (hb : ∀ j, b j = a j.succ)
    (he : ∀ j, e j = b (j.castAdd (n+1))) :
    (auxiliaryPerturbedEquation F c alpha d i).coeff a =
      (if a 0 = d i - b.sum (fun _ k => k) then
        Fin.addCases
          (fun j : Fin (n+1) =>
            (if Finsupp.single (j.natAdd n) 1 = b then 1 else 0) -
            (if ∀ k : Fin (n+1), b (k.natAdd n) = 0 then C ((F j).coeff e) else 0))
          (fun j : Fin n =>
            (if Finsupp.single (j.castSucc.natAdd n) 1 = b then 1 else 0) -
            (if Finsupp.single ((Fin.last n).natAdd n) 1 = b then C (c j) else 0) -
            (if 0 = b then C (alpha j) * X 2 else 0))
          (Fin.cast (Nat.add_comm _ _) i)
        else 0) +
      (if Finsupp.single i.succ (d i) = a then X 0 else 0) := by
  classical
  unfold auxiliaryPerturbedEquation
  rw [homogenized_perturbation_coefficient _ _ _ _ a b hb,
    auxiliaryEquation_coefficient_lookup F c alpha i b e he]

lemma auxiliary_separating_symbolic_coefficient {K : Type} [CommRing K] {n : ℕ}
    (lam : Fin (n+1) → K) (a : Fin (n+(n+1)+1) →₀ ℕ) :
    (auxiliaryHForm lam).coeff a =
      (if Finsupp.single 0 2 = a then X 3 else 0) -
      (∑ j : Fin (n+1),
        if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a
          then C (lam j) else 0) +
      (∑ j : Fin (n+(n+1)),
        if Finsupp.single j.succ 2 = a then X 1^(j.val+1) else 0) := by
  classical
  have hLinear (j : Fin (n+1)) :
      (X 0 : MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K)) *
        (C (C (lam j)) * X (j.natAdd n).succ) =
      monomial (Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1)
        (C (lam j)) := by
    rw [MvPolynomial.X,MvPolynomial.X,C_mul_monomial,monomial_mul]
    simp only [mul_one,one_mul]
  unfold auxiliaryHForm
  rw [coeff_add,coeff_sub,Finset.mul_sum,coeff_sum,coeff_sum]
  simp only [C_mul_X_pow_eq_monomial,hLinear,coeff_monomial]

lemma generator_coeff_add {R : Type} [CommRing R]
    (p q : MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((p+q).coeff u).coeff r = (p.coeff u).coeff r + (q.coeff u).coeff r := by
  rw [coeff_add,Polynomial.coeff_add]
lemma generator_coeff_sub {R : Type} [CommRing R]
    (p q : MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((p-q).coeff u).coeff r = (p.coeff u).coeff r - (q.coeff u).coeff r := by
  rw [coeff_sub,Polynomial.coeff_sub]
lemma generator_coeff_zero {R : Type} [CommRing R] (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((0 : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) = 0 := by
  rw [coeff_zero,Polynomial.coeff_zero]
lemma generator_coeff_ite {R : Type} [CommRing R] (h : Prop) [Decidable h]
    (p q : MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((if h then p else q).coeff u).coeff r =
      if h then (p.coeff u).coeff r else (q.coeff u).coeff r := by
  split_ifs <;> rfl
lemma generator_coeff_sum {R ι : Type} [CommRing R] (s : Finset ι)
    (p : ι → MvPolynomial (Fin 4) (Polynomial R)) (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((∑ i ∈ s,p i).coeff u).coeff r = ∑ i ∈ s,(p i |>.coeff u).coeff r := by
  rw [coeff_sum,Polynomial.finsetSum_coeff]

lemma generator_coeff_one {R : Type} [CommRing R] (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((1 : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if u = 0 ∧ r = 0 then 1 else 0 := by
  classical
  simp only [coeff_one,apply_ite,Polynomial.coeff_one,Polynomial.coeff_zero]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_C {R : Type} [CommRing R] (p : Polynomial R)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((C p : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if u = 0 then p.coeff r else 0 := by
  classical
  simp only [coeff_C,apply_ite,Polynomial.coeff_zero]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_C_C {R : Type} [CommRing R] (a : R)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((C (Polynomial.C a) : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if u = 0 ∧ r = 0 then a else 0 := by
  classical
  rw [generator_coeff_C]
  simp only [Polynomial.coeff_C]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_X_pow {R : Type} [CommRing R] (i : Fin 4) (d : ℕ)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    ((((X i : MvPolynomial (Fin 4) (Polynomial R)) ^ d).coeff u).coeff r) =
      if Finsupp.single i d = u ∧ r = 0 then 1 else 0 := by
  classical
  simp only [X_pow_eq_monomial,coeff_monomial,apply_ite,Polynomial.coeff_one,Polynomial.coeff_zero]
  split_ifs <;> simp_all [Polynomial.coeff_one,Polynomial.coeff_C]

lemma generator_coeff_X {R : Type} [CommRing R] (i : Fin 4)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((X i : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if Finsupp.single i 1 = u ∧ r = 0 then 1 else 0 := by
  simpa only [pow_one] using generator_coeff_X_pow (R := R) i 1 u r

lemma generator_coeff_C_mul_X {R : Type} [CommRing R] (p : Polynomial R) (i : Fin 4)
    (u : Fin 4 →₀ ℕ) (r : ℕ) :
    (((C p * X i : MvPolynomial (Fin 4) (Polynomial R)).coeff u).coeff r) =
      if Finsupp.single i 1 = u then p.coeff r else 0 := by
  classical
  simp only [coeff_C_mul,coeff_X,mul_ite,mul_one,mul_zero,apply_ite,Polynomial.coeff_zero]
  split_ifs <;> simp_all

lemma auxiliary_generator_coefficient_dictionary_proof
    {R : Type} [CommRing R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) :
    (∀ (i : Fin (n+(n+1))) (a : Fin (n+(n+1)+1) →₀ ℕ)
      (b : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
      (hb : ∀ j, b j = a j.succ) (he : ∀ j, e j = b (j.castAdd (n+1)))
      (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
        c alpha d i).coeff a).coeff u).coeff r =
        (if a 0 = d i - b.sum (fun _ k => k) then
          Fin.addCases
            (fun j : Fin (n+1) =>
              (if Finsupp.single (j.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if (∀ k : Fin (n+1), b (k.natAdd n) = 0) ∧ u = 0 ∧ r = 0
                then (F j).coeff e else 0))
            (fun j : Fin n =>
              (if Finsupp.single (j.castSucc.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if Finsupp.single ((Fin.last n).natAdd n) 1 = b ∧ u = 0
                then (c j).coeff r else 0) -
              (if 0 = b ∧ Finsupp.single 2 1 = u then (alpha j).coeff r else 0))
            (Fin.cast (Nat.add_comm _ _) i)
          else 0) +
        (if Finsupp.single i.succ (d i) = a ∧ Finsupp.single 0 1 = u ∧ r = 0
          then 1 else 0)) ∧
    (∀ (a : Fin (n+(n+1)+1) →₀ ℕ) (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryHForm lam).coeff a).coeff u).coeff r =
        (if Finsupp.single 0 2 = a ∧ Finsupp.single 3 1 = u ∧ r = 0 then 1 else 0) -
        (∑ j : Fin (n+1),
          if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a ∧ u = 0
            then (lam j).coeff r else 0) +
        (∑ j : Fin (n+(n+1)),
          if Finsupp.single j.succ 2 = a ∧ Finsupp.single 1 (j.val+1) = u ∧ r = 0
            then 1 else 0)) := by
  classical
  constructor
  · intro i a b e hb he u r
    rw [auxiliary_perturbed_symbolic_coefficient _ c alpha d i a b e hb he]
    generalize Fin.cast (Nat.add_comm _ _) i = j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    all_goals
      simp only [Fin.addCases_left,Fin.addCases_right,generator_coeff_add,generator_coeff_sub,
        generator_coeff_ite,generator_coeff_zero,coeff_map,generator_coeff_one,
        generator_coeff_C_C,generator_coeff_C_mul_X,generator_coeff_C,generator_coeff_X,Polynomial.coeff_C,ite_and]
  · intro a u r
    rw [auxiliary_separating_symbolic_coefficient]
    simp only [generator_coeff_add,generator_coeff_sub,generator_coeff_sum,generator_coeff_ite,
      generator_coeff_zero,generator_coeff_X,generator_coeff_X_pow,generator_coeff_C,ite_and]
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma parametric_auxiliary_generator_coefficient_dictionary_proof
    {R : Type} [CommRing R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial R))
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) :
    (∀ (i : Fin (n+(n+1))) (a : Fin (n+(n+1)+1) →₀ ℕ)
      (b : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
      (hb : ∀ j, b j = a j.succ) (he : ∀ j, e j = b (j.castAdd (n+1)))
      (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryPerturbedEquation F
        c alpha d i).coeff a).coeff u).coeff r =
        (if a 0 = d i - b.sum (fun _ k => k) then
          Fin.addCases
            (fun j : Fin (n+1) =>
              (if Finsupp.single (j.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if (∀ k : Fin (n+1), b (k.natAdd n) = 0) ∧ u = 0
                then ((F j).coeff e).coeff r else 0))
            (fun j : Fin n =>
              (if Finsupp.single (j.castSucc.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if Finsupp.single ((Fin.last n).natAdd n) 1 = b ∧ u = 0
                then (c j).coeff r else 0) -
              (if 0 = b ∧ Finsupp.single 2 1 = u then (alpha j).coeff r else 0))
            (Fin.cast (Nat.add_comm _ _) i)
          else 0) +
        (if Finsupp.single i.succ (d i) = a ∧ Finsupp.single 0 1 = u ∧ r = 0
          then 1 else 0)) ∧
    (∀ (a : Fin (n+(n+1)+1) →₀ ℕ) (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryHForm lam).coeff a).coeff u).coeff r =
        (if Finsupp.single 0 2 = a ∧ Finsupp.single 3 1 = u ∧ r = 0 then 1 else 0) -
        (∑ j : Fin (n+1),
          if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a ∧ u = 0
            then (lam j).coeff r else 0) +
        (∑ j : Fin (n+(n+1)),
          if Finsupp.single j.succ 2 = a ∧ Finsupp.single 1 (j.val+1) = u ∧ r = 0
            then 1 else 0)) := by
  classical
  constructor
  · intro i a b e hb he u r
    rw [auxiliary_perturbed_symbolic_coefficient _ c alpha d i a b e hb he]
    generalize Fin.cast (Nat.add_comm _ _) i = j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    all_goals
      simp only [Fin.addCases_left,Fin.addCases_right,generator_coeff_add,generator_coeff_sub,
        generator_coeff_ite,generator_coeff_zero,coeff_map,generator_coeff_one,
        generator_coeff_C_C,generator_coeff_C_mul_X,generator_coeff_C,generator_coeff_X,Polynomial.coeff_C,ite_and]
  · intro a u r
    rw [auxiliary_separating_symbolic_coefficient]
    simp only [generator_coeff_add,generator_coeff_sub,generator_coeff_sum,generator_coeff_ite,
      generator_coeff_zero,generator_coeff_X,generator_coeff_X_pow,generator_coeff_C,ite_and]

end APSCounting893.Main
end Component_47

section Component_48

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
set_option allowUnsafeReducibility true in
attribute [local reducible] coefficientHomogeneousCount coefficientAffineCount
lemma parametric_generator_affine_value_correct (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (F : Fin (P.n x+1) → MvPolynomial (Fin (P.n x)) (Polynomial ℚ))
    (hInput : ∀ j : Fin (P.n x+1),P.row x = j.val →
      v (P.coefficient x) = ((F j).coeff (coefficientOriginalVector P x)).coeff (generatorCoefficientIndex P x))
    (i : Fin (coefficientAffineCount P x)) (hRow : P.row x = i.val) :
    (parametricGeneratorAffineFormula P b x).eval v =
      Fin.addCases
        (fun j : Fin (P.n x+1) =>
          (if Finsupp.single (j.natAdd (P.n x)) 1 = coefficientAffineVector P x ∧
              generatorAuxiliaryVector P x = 0 ∧ generatorCoefficientIndex P x = 0 then 1 else 0) -
          (if (∀ k : Fin (P.n x+1),coefficientAffineVector P x (k.natAdd (P.n x)) = 0) ∧
              generatorAuxiliaryVector P x = 0 then
            ((F j).coeff (coefficientOriginalVector P x)).coeff (generatorCoefficientIndex P x) else 0))
        (fun j : Fin (P.n x) =>
          (if Finsupp.single (j.castSucc.natAdd (P.n x)) 1 = coefficientAffineVector P x ∧
              generatorAuxiliaryVector P x = 0 ∧ generatorCoefficientIndex P x = 0 then 1 else 0) -
          (if Finsupp.single ((Fin.last (P.n x)).natAdd (P.n x)) 1 = coefficientAffineVector P x ∧
              generatorAuxiliaryVector P x = 0 then
            (generatorParameterPolynomial P b x j.val).coeff (generatorCoefficientIndex P x) else 0) -
          (if 0 = coefficientAffineVector P x ∧ Finsupp.single 2 1 = generatorAuxiliaryVector P x then
            (generatorParameterPolynomial P b x (P.n x+j.val)).coeff (generatorCoefficientIndex P x) else 0))
        (Fin.cast (Nat.add_comm _ _) i) := by
  generalize hq : Fin.cast (Nat.add_comm (P.n x) (P.n x+1)) i = q
  revert hq
  refine Fin.addCases (fun j hq => ?_) (fun j hq => ?_) q
  · have hVal := congrArg Fin.val hq
    simp only [Fin.val_cast,Fin.val_castAdd] at hVal
    have hRowJ : P.row x = j.val := hRow.trans hVal
    have hGraph : coefficientGraphFlag P x = true := by
      simp only [coefficientGraphFlag,hRowJ,decide_eq_true_eq]
      exact j.isLt
    simp only [parametricGeneratorAffineFormula,hGraph,if_true,Fin.addCases_left]
    rw [parametric_generator_graph_value_correct P x v hLen hAux j hRowJ,hInput j hRowJ]
  · have hVal := congrArg Fin.val hq
    simp only [Fin.val_cast,Fin.val_natAdd] at hVal
    have hRowJ : P.row x = P.n x+1+j.val := hRow.trans hVal
    have hGraph : coefficientGraphFlag P x = false := by
      simp only [coefficientGraphFlag,hRowJ,decide_eq_false_iff_not]
      omega
    simp only [parametricGeneratorAffineFormula,hGraph,if_false,Fin.addCases_right]
    exact generator_line_value_correct P b x v hLen hAux j hRowJ
lemma parametric_generator_perturbed_coefficient_correct (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (F : Fin (P.n x+1) → MvPolynomial (Fin (P.n x)) (Polynomial ℚ))
    (hInput : ∀ j : Fin (P.n x+1),P.row x = j.val →
      v (P.coefficient x) = ((F j).coeff (coefficientOriginalVector P x)).coeff (generatorCoefficientIndex P x))
    (degrees : Fin (coefficientAffineCount P x) → ℕ)
    (i : Fin (coefficientAffineCount P x)) (hRow : P.row x = i.val) (hDegree : P.degree x = degrees i) :
    (parametricGeneratorPerturbedFormula P b x).eval v =
      (((auxiliaryPerturbedEquation F
        (fun j => generatorParameterPolynomial P b x j.val)
        (fun j => generatorParameterPolynomial P b x (P.n x+j.val)) degrees i).coeff
          (coefficientHomogeneousVector P x)).coeff (generatorAuxiliaryVector P x)).coeff
            (generatorCoefficientIndex P x) := by
  classical
  have hCoefficient := (parametric_auxiliary_generator_coefficient_dictionary_proof F
    (fun j => generatorParameterPolynomial P b x j.val)
    (fun j => generatorParameterPolynomial P b x (P.n x+j.val)) (fun _ => 0) degrees).1 i
    (coefficientHomogeneousVector P x) (coefficientAffineVector P x) (coefficientOriginalVector P x)
    (fun _ => rfl) (fun _ => rfl) (generatorAuxiliaryVector P x) (generatorCoefficientIndex P x)
  rw [hCoefficient]
  simp only [parametricGeneratorPerturbedFormula,binary_rational_formula_add_value,masked_rational_formula_value,
    coefficient_homogenizing_flag_correct P x hLen,
    coefficient_perturbation_flag_correct P x hLen i hRow,hDegree,
    generator_one_at_value P (fun _ => 0) (fun _ => 1) x hAux 0 rfl,ite_and]
  rw [parametric_generator_affine_value_correct P b x v hLen hAux F hInput i hRow]
  simp only [ite_and]
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
set_option allowUnsafeReducibility true in
attribute [local reducible] coefficientHomogeneousCount coefficientAffineCount
lemma generator_auxiliary_vector_pull (P : ResultantCoefficientData) (x : Word) (j : ℕ) :
    generatorAuxiliaryVector (pullCoefficientData P unframe) (differenceIndexWord (x,j)) =
      generatorAuxiliaryVector P x := by
  simp only [generatorAuxiliaryVector,pullCoefficientData,Function.comp_apply,differenceIndexWord,
    unframe_frame_append]
lemma generator_coefficient_index_pull (P : ResultantCoefficientData) (x : Word) (j : ℕ) :
    generatorCoefficientIndex (pullCoefficientData P unframe) (differenceIndexWord (x,j)) =
      generatorCoefficientIndex P x := by
  simp only [generatorCoefficientIndex,pullCoefficientData,Function.comp_apply,differenceIndexWord,
    unframe_frame_append]
lemma generator_parameter_polynomial_pull (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j l : ℕ) :
    generatorParameterPolynomial (pullCoefficientData P unframe) (b ∘ unframe)
      (differenceIndexWord (x,j)) l = generatorParameterPolynomial P b x l := by
  change generatorParameterPolynomial P b (unframe (differenceIndexWord (x,j))) l = _
  simp only [differenceIndexWord,unframe_frame_append]

lemma generator_leading_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length) :
    (generatorLeadingFormula P x).eval v =
      if Finsupp.single 0 2 = coefficientHomogeneousVector P x ∧
          Finsupp.single 3 1 = generatorAuxiliaryVector P x ∧ generatorCoefficientIndex P x = 0
        then 1 else 0 := by
  simp only [generatorLeadingFormula,masked_rational_formula_value,
    generator_one_at_value P (fun _ => 3) (fun _ => 1) x hAux 3 rfl,
    coefficient_leading_flag_correct P x hLen,ite_and]
lemma generator_linear_branch_value_correct (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (j : Fin (P.n x+1)) :
    (generatorLinearBranch P b (differenceIndexWord (x,j.val))).eval v =
      if Finsupp.single 0 1+Finsupp.single (j.natAdd (P.n x)).succ 1 = coefficientHomogeneousVector P x ∧
          generatorAuxiliaryVector P x = 0 then
        (generatorParameterPolynomial P b x (P.n x+P.n x+j.val)).coeff (generatorCoefficientIndex P x) else 0 := by
  have hWord : 5 ≤ (differenceIndexWord (x,j.val)).length := by
    simp only [differenceIndexWord,List.length_append,length_frame]
    omega
  simp only [generatorLinearBranch,masked_rational_formula_value,coefficient_scalar_formula_value,
    generator_scalar_value_eq_parameter_coeff]
  simp only [coefficient_indexed_linear_flag_correct P x hLen j,
    generator_auxiliary_zero_flag_correct (pullCoefficientData P unframe) _ hWord,
    generator_auxiliary_vector_pull,generator_coefficient_index_pull,generator_parameter_polynomial_pull]
  simp only [pullCoefficientData,Function.comp_apply,coefficientTermIndex,differenceIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,ite_and]

lemma generator_quadratic_branch_value_correct (P : ResultantCoefficientData)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (j : Fin (coefficientAffineCount P x)) :
    (generatorQuadraticBranch P (differenceIndexWord (x,j.val))).eval v =
      if Finsupp.single j.succ 2 = coefficientHomogeneousVector P x ∧
          Finsupp.single 1 (j.val+1) = generatorAuxiliaryVector P x ∧ generatorCoefficientIndex P x = 0
        then 1 else 0 := by
  have hWord : 5 ≤ (differenceIndexWord (x,j.val)).length := by
    simp only [differenceIndexWord,List.length_append,length_frame]
    omega
  simp only [generatorQuadraticBranch,masked_rational_formula_value]
  simp only [coefficient_indexed_quadratic_flag_correct P x hLen j,
    generator_one_at_value (pullCoefficientData P unframe) (fun _ => 1)
      (fun z => coefficientTermIndex z+1) (differenceIndexWord (x,j.val)) hWord 1 rfl,
    generator_auxiliary_vector_pull,generator_coefficient_index_pull]
  simp only [coefficientTermIndex,differenceIndexWord,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,ite_and]

lemma generator_separating_coefficient_correct (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length) :
    (generatorSeparatingFormula P b x).eval v =
      (((auxiliaryHForm (fun j : Fin (P.n x+1) =>
        generatorParameterPolynomial P b x (P.n x+P.n x+j.val))).coeff
          (coefficientHomogeneousVector P x)).coeff (generatorAuxiliaryVector P x)).coeff
            (generatorCoefficientIndex P x) := by
  classical
  have hCoefficient := (auxiliary_generator_coefficient_dictionary
    (fun _ : Fin (P.n x+1) => (0 : MvPolynomial (Fin (P.n x)) ℚ))
    (fun _ => 0) (fun _ => 0)
    (fun j => generatorParameterPolynomial P b x (P.n x+P.n x+j.val)) (fun _ => 0)).2
    (coefficientHomogeneousVector P x) (generatorAuxiliaryVector P x) (generatorCoefficientIndex P x)
  rw [hCoefficient]
  simp only [generatorSeparatingFormula,binary_rational_formula_add_value,coefficient_subtract_formula_value,
    generator_leading_value_correct P x v hLen hAux,generatorLinearSum,generatorQuadraticSum,eval,
    generator_linear_branch_value_correct P b x v hLen hAux,
    generator_quadratic_branch_value_correct P x v hLen hAux]
end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
set_option allowUnsafeReducibility true in
attribute [local reducible] coefficientHomogeneousCount coefficientAffineCount
lemma parametric_generator_resultant_coefficient_correct (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (hAux : 5 ≤ x.length)
    (F : Fin (P.n x+1) → MvPolynomial (Fin (P.n x)) (Polynomial ℚ))
    (hInput : ∀ j : Fin (P.n x+1),P.row x = j.val →
      v (P.coefficient x) = ((F j).coeff (coefficientOriginalVector P x)).coeff (generatorCoefficientIndex P x))
    (degrees : Fin (coefficientAffineCount P x) → ℕ)
    (k : Fin (coefficientHomogeneousCount P x)) (hRow : P.row x = k.val)
    (hDegree : P.degree x = Fin.lastCases 2 degrees k) :
    (parametricGeneratorResultantCoefficientFormula P b x).eval v =
      (((Fin.lastCases
        (auxiliaryHForm (fun j : Fin (P.n x+1) =>
          generatorParameterPolynomial P b x (P.n x+P.n x+j.val)))
        (auxiliaryPerturbedEquation F
          (fun j => generatorParameterPolynomial P b x j.val)
          (fun j => generatorParameterPolynomial P b x (P.n x+j.val)) degrees) k :
          MvPolynomial (Fin (coefficientHomogeneousCount P x)) (MvPolynomial (Fin 4) (Polynomial ℚ))).coeff
            (coefficientHomogeneousVector P x)).coeff (generatorAuxiliaryVector P x)).coeff
              (generatorCoefficientIndex P x) := by
  revert hRow hDegree
  refine Fin.lastCases (fun hRow hDegree => ?_) (fun i hRow hDegree => ?_) k
  · have hLast : coefficientLastFlag P x = true := by
      simp only [coefficientLastFlag,Fin.val_last] at hRow ⊢
      exact decide_eq_true hRow
    simp only [parametricGeneratorResultantCoefficientFormula,hLast,if_true,Fin.lastCases_last]
    exact generator_separating_coefficient_correct P b x v hLen hAux
  · have hLast : coefficientLastFlag P x = false := by
      simp only [coefficientLastFlag,decide_eq_false_iff_not]
      have hi := i.isLt
      simp only [Fin.val_castSucc] at hRow
      omega
    simp only [parametricGeneratorResultantCoefficientFormula,hLast,if_false,Fin.lastCases_castSucc]
    exact parametric_generator_perturbed_coefficient_correct P b x v hLen hAux F hInput degrees i hRow (by simpa only [Fin.lastCases_castSucc] using hDegree)
end APSCounting893.Main
end Component_50

section Component_51
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def parametricGeneratorCoefficientSemanticSpec (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ) (n : ℕ) : Prop :=
  ∀ (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial ℚ))
    (degrees : Fin (n+(n+1)) → ℕ) (k : Fin (n+(n+1)+1)),
    n+(n+1)+1≤x.length → 5≤x.length →
    P.row x=k.val → P.degree x=Fin.lastCases 2 degrees k →
    (∀ j : Fin (n+1),P.row x=j.val → v (P.coefficient x)=
      ((F j).coeff (Finsupp.equivFunOnFinite.symm
        (fun i : Fin n => P.exponent x/(P.innerBase x)^(i.val+1)%P.innerBase x))).coeff
          (generatorCoefficientIndex P x)) →
    (parametricGeneratorResultantCoefficientFormula P b x).eval v=
      (flattenPolynomialParameter
        ((Fin.lastCases
          (auxiliaryHForm (fun j : Fin (n+1) => generatorParameterPolynomial P b x (n+n+j.val)))
          (auxiliaryPerturbedEquation F
            (fun j => generatorParameterPolynomial P b x j.val)
            (fun j => generatorParameterPolynomial P b x (n+j.val)) degrees) k :
            MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ))).coeff
          (Finsupp.equivFunOnFinite.symm
            (fun i : Fin (n+(n+1)+1) => P.exponent x/(P.innerBase x)^i.val%P.innerBase x)))).coeff
        ((generatorAuxiliaryVector P x).cons (generatorCoefficientIndex P x))
lemma parametric_generator_coefficient_semantic_spec (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (v : Word → ℚ) : parametricGeneratorCoefficientSemanticSpec P b x v (P.n x) := by
  intro F degrees k hLen hAux hRow hDegree hInput
  rw [flatten_polynomial_parameter_coeff]
  exact parametric_generator_resultant_coefficient_correct P b x v hLen hAux F hInput degrees k hRow hDegree
lemma parametric_generator_coefficient_semantic_spec_of_dimension
    (P : ResultantCoefficientData) (b : Word → ℕ) (x : Word) (v : Word → ℚ) (n : ℕ) (hn : P.n x=n) :
    parametricGeneratorCoefficientSemanticSpec P b x v n :=
  Eq.mp (congrArg (parametricGeneratorCoefficientSemanticSpec P b x v) hn)
    (parametric_generator_coefficient_semantic_spec P b x v)
end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma option_right_monomial {R σ:Type} [CommSemiring R] (m:Option σ →₀ ℕ) (r:R) :
    optionEquivRight R σ (monomial m r)=monomial m.some (Polynomial.monomial (m none) r) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq,←Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Option.elim_none,
      Option.elim_some,map_mul,mul_assoc]
    simp only [mul_comm,map_finsuppProd,map_pow]
    rfl
  · simp
  · intros;rw [pow_add]
lemma option_right_coefficient {R σ:Type} [CommSemiring R]
    (n:Option σ →₀ ℕ) (P:MvPolynomial (Option σ) R) :
    ((optionEquivRight R σ P).coeff n.some).coeff (n none)=P.coeff n := by
  induction P using MvPolynomial.induction_on' generalizing n with
  | monomial m r=>
    classical
    rw [option_right_monomial]
    simp only [MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,apply_ite,Polynomial.coeff_zero]
    by_cases hm:m=n
    · simp [hm]
    · rw [if_neg hm]
      by_cases hSome:m.some=n.some
      · rw [if_pos hSome,Polynomial.coeff_monomial]
        have hNone:m none≠n none := by
          intro hNone
          apply hm
          apply Finsupp.ext
          intro i
          cases i with
          | none=>exact hNone
          | some i=>exact congrArg (fun e:σ →₀ ℕ=>e i) hSome
        simp only [hNone,ite_false]
      · rw [if_neg hSome,Polynomial.coeff_zero]
  | add P Q hP hQ=>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hP,hQ]
lemma option_right_coefficient_aux {R σ:Type} [CommSemiring R]
    (e:σ →₀ ℕ) (P:MvPolynomial (Option σ) R) (k:ℕ) :
    ((optionEquivRight R σ P).coeff e).coeff k=P.coeff (e.optionElim k) := by
  simpa using option_right_coefficient (e.optionElim k) P
end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def finitePolynomialCoefficientEquiv (R:Type) [CommSemiring R] (n:ℕ) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (MvPolynomial.renameEquiv R (_root_.finSuccEquiv n)).trans (MvPolynomial.optionEquivRight R (Fin n))
lemma finite_polynomial_coefficient_equiv_coeff {R:Type} [CommSemiring R] (n:ℕ)
    (P:MvPolynomial (Fin (n+1)) R) (e:Fin n →₀ ℕ) (k:ℕ) :
    ((finitePolynomialCoefficientEquiv R n P).coeff e).coeff k=P.coeff (e.cons k) := by
  change ((optionEquivRight R (Fin n) (rename (_root_.finSuccEquiv n) P)).coeff e).coeff k=_
  rw [option_right_coefficient_aux]
  have hMap:(e.cons k).mapDomain (_root_.finSuccEquiv n)=e.optionElim k := by
    apply Finsupp.ext
    intro i
    cases i <;> simp
  rw [←hMap,MvPolynomial.coeff_rename_mapDomain _ (_root_.finSuccEquiv n).injective]
lemma finite_polynomial_coefficient_degree_lt (n B:ℕ) (hB:0 < B)
    (P:MvPolynomial (Fin (n+1)) ℤ)
    (hSupport:∀m∈P.support,∀i,m i < B) (e:Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree < B := by
  by_cases hZero:(finitePolynomialCoefficientEquiv ℤ n P).coeff e=0
  · simpa only [hZero,Polynomial.natDegree_zero] using hB
  · have hCoeff:((finitePolynomialCoefficientEquiv ℤ n P).coeff e).coeff
        ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree≠0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hZero
    rw [finite_polynomial_coefficient_equiv_coeff] at hCoeff
    have hh:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) 0
    simpa using hh
end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma bounded_digit_truncation (t B m i : ℕ) (hi : i < m) :
    (t%B^m)/B^i%B=t/B^i%B := by
  have hm : m=i+(m-i) := by omega
  conv_lhs => rw [hm,pow_add,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega : m-i≠0))
lemma replace_first_bounded_digit (t B r g : ℕ) (hB : 0<B) (hg : g<B) :
    Finsupp.equivFunOnFinite.symm (fun i : Fin (r+1) =>
      (((t%B^(r+1))/B)*B+g)/B^i.val%B)=
    (Finsupp.equivFunOnFinite.symm (fun i : Fin r => t/B^(i.val+1)%B)).cons g := by
  classical
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Nat.add_mod,Nat.mod_eq_of_lt hg]
  · change (((t%B^(r+1))/B)*B+g)/B^(j.val+1)%B=t/B^(j.val+1)%B
    have hd : (((t%B^(r+1))/B)*B+g)/B=(t%B^(r+1))/B := by
      rw [Nat.mul_comm ((t%B^(r+1))/B) B,Nat.mul_add_div hB]
      simp [Nat.div_eq_of_lt hg]
    calc
      _ = ((((t%B^(r+1))/B)*B+g)/B)/B^j.val%B := by simp only [Nat.div_div_eq_div_mul,pow_succ']
      _ = ((t%B^(r+1))/B)/B^j.val%B := by rw [hd]
      _ = (t%B^(r+1))/B^(j.val+1)%B := by simp only [Nat.div_div_eq_div_mul,pow_succ']
      _ = t/B^(j.val+1)%B := by
        exact bounded_digit_truncation t B (r+1) (j.val+1) (by omega)
lemma parametric_coefficient_packing {R : Type} [CommRing R] {r : ℕ}
    (H : MvPolynomial (Fin (r+1)) R) (D t g : ℕ) (hDegree : H.totalDegree≤D) :
    let base := D+2
    let a := if g<base then ((t%base^(r+1))/base)*base+g else D+1
    H.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin (r+1) => a/base^i.val%base))=
      ((finitePolynomialCoefficientEquiv R r H).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin r => t/base^(i.val+1)%base))).coeff g := by
  classical
  dsimp only
  rw [finite_polynomial_coefficient_equiv_coeff]
  by_cases hg : g<D+2
  · rw [if_pos hg,replace_first_bounded_digit t (D+2) r g (by omega) hg]
  · rw [if_neg hg]
    have hZero (e : Fin (r+1) →₀ ℕ) (he : D<e 0) : H.coeff e=0 := by
      by_contra hn
      have hMem := MvPolynomial.mem_support_iff.mpr hn
      have h := MvPolynomial.degreeOf_le_iff.mp
        (MvPolynomial.degreeOf_le_totalDegree H 0) e hMem
      omega
    rw [hZero _ (by simp [Nat.mod_eq_of_lt (by omega : D+1<D+2)]),hZero _ (by simp;omega)]
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma parametric_query_original_input_value_at_word
    (n bound boxBase parameterBase : Word → ℕ) (input : Word × (ℕ × ℕ) → Word)
    (F : Word → ℕ) (x w : Word) (r D : ℕ)
    (H : Fin (r+1) → MvPolynomial (Fin (r+1)) ℚ)
    (hn : n x=r) (hD : bound x=D) (hRoot : generatorQueryRoot w=x)
    (hLength : r+1≤w.length) (hDegree : ∀ j,(H j).totalDegree≤D)
    (hInput : ∀ (j : Fin (r+1)) (t : ℕ),rationalNodeValue F (input (x,(j.val,t)))=
      (H j).coeff (Finsupp.equivFunOnFinite.symm
        (fun i : Fin (r+1) => t/(D+2)^i.val%(D+2))))
    (j : Fin (r+1))
    (hRow : (parametricGeneratorQueryData n bound boxBase parameterBase input).row w=j.val) :
    let P := parametricGeneratorQueryData n bound boxBase parameterBase input
    rationalNodeValue F (P.coefficient w)=
      ((finitePolynomialCoefficientEquiv ℚ r (H j)).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin r => P.exponent w/(P.innerBase w)^(i.val+1)%P.innerBase w))).coeff
        (generatorCoefficientIndex P w) := by
  dsimp only
  let P := parametricGeneratorQueryData n bound boxBase parameterBase input
  let Q : ResultantCoefficientData := {generatorCoefficientQueryData n bound boxBase input (fun _ => (false,0)) with
    gridPoint := fun w => generatorQueryOuterIndex w/boxBase (generatorQueryRoot w)}
  let g := generatorCoefficientIndex Q w
  let t := generatorQueryInnerIndex w
  have hGP : generatorCoefficientIndex P w=g := rfl
  rw [hGP]
  dsimp only [parametricGeneratorQueryData,generatorCoefficientQueryData] at hRow
  have hPower : boundedKroneckerPower (w,(bound (generatorQueryRoot w)+2,n (generatorQueryRoot w)+1))=(D+2)^(r+1) := by
    rw [hRoot,hD,hn,boundedKroneckerPower_of_le w (D+2) (r+1) hLength]
  have hIndex : parametricOriginalCoefficientIndex n bound Q w=
      if g<D+2 then ((t%(D+2)^(r+1))/(D+2))*(D+2)+g else D+1 := by
    unfold parametricOriginalCoefficientIndex
    change (if g<bound (generatorQueryRoot w)+2 then
      (t%boundedKroneckerPower (w,(bound (generatorQueryRoot w)+2,n (generatorQueryRoot w)+1)))/
        (bound (generatorQueryRoot w)+2)*(bound (generatorQueryRoot w)+2)+g else bound (generatorQueryRoot w)+1)=_
    rw [hPower,hRoot,hD]
  have hCoeff : P.coefficient w=input (generatorQueryRoot w,(generatorQueryRow w,
      parametricOriginalCoefficientIndex n bound Q w)) := rfl
  rw [hCoeff,hRoot,hRow,hIndex,hInput j,
    parametric_coefficient_packing (H j) D t g (hDegree j)]
  have hVec : (Finsupp.equivFunOnFinite.symm (fun i : Fin r => t/(D+2)^(i.val+1)%(D+2)))=
      Finsupp.equivFunOnFinite.symm (fun i : Fin r => P.exponent w/(P.innerBase w)^(i.val+1)%P.innerBase w) := by
    apply congrArg Finsupp.equivFunOnFinite.symm
    funext i
    change t/(D+2)^(i.val+1)%(D+2)=t/(bound (generatorQueryRoot w)+2)^(i.val+1)%(bound (generatorQueryRoot w)+2)
    rw [hRoot,hD]
  rw [hVec]
end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma virtual_parameter_polynomial_monomial (P : ResultantCoefficientData)
    (n base : Word → ℕ) (w : Word) (r B j : ℕ)
    (hn : n w=r) (hBase : base w=B) (hB : 1≤B)
    (hLength : 3*r+1≤w.length) (hj : j≤3*r)
    (hScalar : ∀ t,P.scalar (w,t)=parametricVirtualScalar n base (w,t)) :
    generatorParameterPolynomial P (parametricParameterBlock n base) w j=Polynomial.X^(B^(j+1)) := by
  classical
  have hBlock := parametric_parameter_block_value n base w r B hn hBase hLength
  have hPower : B^(j+1)<B^(3*r+1)+1 := by
    have h := Nat.pow_le_pow_right hB (by omega : j+1≤3*r+1)
    omega
  ext e
  rw [generator_parameter_polynomial_coeff,hBlock]
  by_cases he : e<B^(3*r+1)+1
  · rw [if_pos he]
    unfold coefficientSignedValue
    rw [hScalar,parametric_virtual_scalar_coefficient n base w r B j e hn hBase hLength hj he]
    simp [Polynomial.coeff_X_pow,eq_comm]
  · rw [if_neg he,Polynomial.coeff_X_pow]
    have hNe : B^(j+1)≠e := by omega
    simp [Ne.symm hNe]
end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma generator_coefficient_work_word_length (x : Word) (i t v : ℕ) :
    x.length ≤ (generatorCoefficientWorkWord (x,(i,(t,v)))).length ∧
    5 ≤ (generatorCoefficientWorkWord (x,(i,(t,v)))).length := by
  simp only [generatorCoefficientWorkWord,coefficientSourceWorkWord,List.length_append,length_frame]
  omega
lemma generator_query_outer_vector (n bound boxBase : Word → ℕ)
    (input : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ) (w : Word) :
    let P := generatorCoefficientQueryData n bound boxBase input scalar
    (generatorAuxiliaryVector P w).cons (generatorCoefficientIndex P w) =
      Finsupp.equivFunOnFinite.symm (fun i : Fin 5 =>
        generatorQueryOuterIndex w/(boxBase (generatorQueryRoot w))^i.val%boxBase (generatorQueryRoot w)) := by
  classical
  dsimp only
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [generatorAuxiliaryVector,generatorCoefficientIndex,generatorCoefficientQueryData]
  · simp [generatorAuxiliaryVector,generatorCoefficientIndex,generatorCoefficientQueryData,Nat.add_comm]
lemma generator_query_degree_eq (n bound boxBase : Word → ℕ)
    (input : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ) (w : Word) :
    (generatorCoefficientQueryData n bound boxBase input scalar).degree w =
      if generatorQueryRow w < n (generatorQueryRoot w)+(n (generatorQueryRoot w)+1)
        then bound (generatorQueryRoot w) else 2 := rfl

end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma parametric_generator_parameter_correctness_at_word
    (n bound boxBase parameterBase : Word → ℕ) (input : Word × (ℕ × ℕ) → Word)
    (oracle : Word → ℕ) (x w : Word) (r D B : ℕ)
    (H : Fin (r+1) → MvPolynomial (Fin (r+1)) ℚ)
    (hn : n x=r) (hD : bound x=D) (hB : parameterBase x=B) (hBpos : 1≤B)
    (hRoot : generatorQueryRoot w=x) (hLength : r+(r+1)+1≤w.length)
    (hAux : 5≤w.length) (hVirtualLength : 3*r+1≤w.length)
    (hDegree : ∀ j,(H j).totalDegree≤D)
    (hInput : ∀ (j : Fin (r+1)) (t : ℕ),rationalNodeValue oracle (input (x,(j.val,t)))=
      (H j).coeff (Finsupp.equivFunOnFinite.symm
        (fun i : Fin (r+1) => t/(D+2)^i.val%(D+2))))
    (k : Fin (r+(r+1)+1))
    (hRow : (parametricGeneratorQueryData n bound boxBase parameterBase input).row w=k.val) :
    let P := parametricGeneratorQueryData n bound boxBase parameterBase input
    let b := parametricParameterBlock (n ∘ generatorQueryRoot) (parameterBase ∘ generatorQueryRoot)
    let params : ℕ → Polynomial ℚ := fun j => Polynomial.X^(B^(j+1))
    (parametricGeneratorResultantCoefficientFormula P b w).eval (rationalNodeValue oracle)=
      (flattenPolynomialParameter
        ((Fin.lastCases
          (auxiliaryHForm (fun j : Fin (r+1) => params (r+r+j.val)))
          (auxiliaryPerturbedEquation (fun j => finitePolynomialCoefficientEquiv ℚ r (H j))
            (fun j => params j.val) (fun j => params (r+j.val)) (fun _ => D)) k :
            MvPolynomial (Fin (r+(r+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ))).coeff
          (Finsupp.equivFunOnFinite.symm
            (fun i : Fin (r+(r+1)+1) => P.exponent w/(P.innerBase w)^i.val%P.innerBase w)))).coeff
        ((generatorAuxiliaryVector P w).cons (generatorCoefficientIndex P w)) := by
  dsimp only
  let P := parametricGeneratorQueryData n bound boxBase parameterBase input
  let b := parametricParameterBlock (n ∘ generatorQueryRoot) (parameterBase ∘ generatorQueryRoot)
  have hnW : P.n w=r := by
    change n (generatorQueryRoot w)=r
    rw [hRoot,hn]
  have hDegreeW : P.degree w=Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => D) k := by
    dsimp only [P,parametricGeneratorQueryData,generatorCoefficientQueryData]
    change (if generatorQueryRow w<n (generatorQueryRoot w)+(n (generatorQueryRoot w)+1) then bound (generatorQueryRoot w) else 2)=_
    have hRow' : generatorQueryRow w=k.val := hRow
    rw [hRoot,hn,hD,hRow']
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp
    · simp [i.isLt]
  have hInputActual := parametric_query_original_input_value_at_word n bound boxBase parameterBase input
    oracle x w r D H hn hD hRoot (by omega) hDegree hInput
  have hnVirtual : (n ∘ generatorQueryRoot) w=r := by simp only [Function.comp_apply,hRoot,hn]
  have hBaseVirtual : (parameterBase ∘ generatorQueryRoot) w=B := by simp only [Function.comp_apply,hRoot,hB]
  have hParam (j : ℕ) (hj : j≤3*r) : generatorParameterPolynomial P b w j=Polynomial.X^(B^(j+1)) :=
    virtual_parameter_polynomial_monomial P (n ∘ generatorQueryRoot) (parameterBase ∘ generatorQueryRoot)
      w r B j hnVirtual hBaseVirtual hBpos hVirtualLength hj (fun _ => rfl)
  have hResult := parametric_generator_coefficient_semantic_spec_of_dimension P b w (rationalNodeValue oracle)
    r hnW (fun j => finitePolynomialCoefficientEquiv ℚ r (H j)) (fun _ => D) k
      hLength hAux hRow hDegreeW hInputActual
  have hc : (fun j : Fin r => generatorParameterPolynomial P b w j.val)=
      (fun j : Fin r => (Polynomial.X^(B^(j.val+1)) : Polynomial ℚ)) := by
    funext j
    exact hParam j.val (by omega)
  have ha : (fun j : Fin r => generatorParameterPolynomial P b w (r+j.val))=
      (fun j : Fin r => (Polynomial.X^(B^(r+j.val+1)) : Polynomial ℚ)) := by
    funext j
    exact hParam (r+j.val) (by omega)
  have hl : (fun j : Fin (r+1) => generatorParameterPolynomial P b w (r+r+j.val))=
      (fun j : Fin (r+1) => (Polynomial.X^(B^(r+r+j.val+1)) : Polynomial ℚ)) := by
    funext j
    exact hParam (r+r+j.val) (by omega)
  rw [hc,ha,hl] at hResult
  exact hResult
end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_common_degree_sample_metadata_proof :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ),
        ValidCircuit .rational C →
        let x := C.encode++encodeList encodeInt xs
        n x = r ∧ bound x = 2^(C.gates.length+1) ∧
        (∀ i, i < r+(r+1) → degree (x,i) = 2^(C.gates.length+1)) ∧
        degree (x,r+(r+1)) = 2 := by
  obtain ⟨data,hData,hDataValue⟩ := native_sampled_circuit_input_data
  obtain ⟨D,O,B,hD,hO,hB,hBValue,hDegrees⟩ := circuit_formal_degree_metadata
  let raw : Word → RawCircuit := fun w => (data w).1.1
  have hRaw : ComputableTidilyInPolyTime raw encBits encRawCircuit := hData.fst'.fst'
  let n : Word → ℕ := fun w => (raw w).1
  let bound : Word → ℕ := fun w => B (raw w)
  let degree : Word × ℕ → ℕ := fun q =>
    if q.2 < n q.1+(n q.1+1) then bound q.1 else 2
  have hn : ComputableTidilyInPolyTime n encBits encNat := hRaw.fst'
  have hBound : ComputableTidilyInPolyTime bound encBits encNat := hB.comp hRaw
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' hi (binary_add' (hn.comp hx) (binary_add' (hn.comp hx) (const 1))))
      (hBound.comp hx) (const 2)
  refine ⟨n,bound,degree,hn,hBound,hDegree,?_⟩
  intro r C xs hValid
  dsimp only
  let x := C.encode++encodeList encodeInt xs
  have hRawValue : raw x = C.raw :=
    congrArg (fun z : (RawCircuit × Word) × List (Bool × ℕ) => z.1.1)
      (hDataValue r C xs hValid)
  have hnValue : n x = r := by
    change (raw x).1 = r
    rw [hRawValue]
    rfl
  have hBoundValue : bound x = 2^(C.gates.length+1) := by
    change B (raw x) = _
    rw [hRawValue,hBValue]
    simp only [ArithmeticCircuit.raw,List.length_map]
  refine ⟨hnValue,hBoundValue,?_,?_⟩
  · intro i hi
    change (if i < n x+(n x+1) then bound x else 2) = _
    rw [hnValue,hBoundValue,if_pos hi]
  · change (if r+(r+1) < n x+(n x+1) then bound x else 2) = 2
    rw [hnValue,if_neg (lt_irrefl _)]
end APSCounting893.Main
end Component_61

section Component_62
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_general_sampled_scalar_data :
    ∃ scalar : Word × ℕ → Bool × ℕ,
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (j : ℕ),
        ValidCircuit .rational C →
        scalar (C.encode++encodeList encodeInt xs,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨data,hData,hValue⟩ := native_sampled_circuit_input_data
  let scalar : Word × ℕ → Bool × ℕ := fun q => ((data q.1).2[q.2]?).getD (false,0)
  have hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) :=
    listGetD_binary (encA:=encPair encBool encNat) (false,0)
      (hData.comp (fst encBits encNat)).snd' (snd encBits encNat)
  refine ⟨scalar,hScalar,?_⟩
  intro n C xs j hValid
  dsimp only [scalar]
  rw [hValue n C xs hValid]
  simp only [List.getElem?_map]
  cases h : xs[j]? <;> simp [h]
end APSCounting893.Main
end Component_62

section Component_63
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def generatorSampleWord {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) : Word :=
  frame (C.encode++encodeList encodeInt xs)++b.bits
def generatorSampleBlock (x : Word) : ℕ := ofBits (dropFrame x)
lemma native_generator_sample_block : ComputableTidilyInPolyTime generatorSampleBlock encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma generator_sample_word_block {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) :
    generatorSampleBlock (generatorSampleWord C xs b) = b := by
  simp only [generatorSampleBlock,generatorSampleWord,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma native_generator_sample_input_data :
    ∃ (n bound : Word → ℕ) (scalar : Word × ℕ → Bool × ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ) (b : ℕ),
        ValidCircuit .rational C →
        n (generatorSampleWord C xs b) = r ∧
        bound (generatorSampleWord C xs b) = 2^(C.gates.length+1) ∧
        ∀ j : ℕ,scalar (generatorSampleWord C xs b,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨n,bound,degree,hn,hBound,hDegree,hValue⟩ := native_common_degree_sample_metadata_proof
  obtain ⟨scalar,hScalar,hScalarValue⟩ := native_general_sampled_scalar_data
  refine ⟨n ∘ unframe,bound ∘ unframe,(fun q => scalar (unframe q.1,q.2)),
    hn.comp ComputableTidilyInPolyTime.unframe,hBound.comp ComputableTidilyInPolyTime.unframe,
    hScalar.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat)),?_⟩
  intro r C xs b hValid
  simp only [Function.comp_apply,generatorSampleWord,unframe_frame_append]
  obtain ⟨hN,hD,hRest⟩ := hValue r C xs hValid
  exact ⟨hN,hD,fun j => hScalarValue r C xs j hValid⟩
end APSCounting893.Main
end Component_63

section Component_64
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode :
    ComputableTidilyInPolyTime (fun p : Word × List ℕ => formulaNodeCode p.1 p.2)
      (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_64

section Component_65
namespace APSCounting893.Main
lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by simp [encodeNat]
lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_67

section Component_68
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_70

section Component_71
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_71

section Component_72
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_72

section Component_73
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_73

section Component_74
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma parametric_circuit_coefficient_nodes_proof (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × (ℕ × ℕ)) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length≤2^polyBound c d z.length) ∧ RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat (encPair encNat encNat))) encBits ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit (r+1)) (B : ℕ) (hOutput : C.outputs.length=r+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 1≤B →
        ∀ (k : Fin (r+(r+1)+1)) (t v : ℕ),
          let x := generatorSampleWord C [] B
          let D := 2^(C.gates.length+1)
          let F := fun j : Fin (r+1) => finitePolynomialCoefficientEquiv ℚ r
            (circuitPolynomials .rational C (Fin.cast hOutput.symm j))
          let params : ℕ → Polynomial ℚ := fun j => Polynomial.X^(B^(j+1))
          let forms : Fin (r+(r+1)+1) →
              MvPolynomial (Fin (r+(r+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
            Fin.lastCases (auxiliaryHForm (fun j : Fin (r+1) => params (r+r+j.val)))
              (auxiliaryPerturbedEquation F (fun j => params j.val) (fun j => params (r+j.val)) (fun _ => D))
          rationalNodeValue G (source (x,(k.val,(t,v))))=
            (MvPolynomial.rename Fin.succ (flattenPolynomialParameter ((forms k).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin (r+(r+1)+1) => t/(D+2)^i.val%(D+2)))))).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin 6 => v/(boxBase x)^i.val%boxBase x)) := by
  obtain ⟨F,c,d,original,hFBits,hFHeight,hFPositive,hOriginal,hOriginalValue⟩ :=
    common_degree_sampled_circuit_coefficient_nodes
  obtain ⟨n0,bound,scalar,hn0,hBound,hScalar,hMetadata⟩ := native_generator_sample_input_data
  let n : Word → ℕ := fun x => n0 x-1
  have hn : ComputableTidilyInPolyTime n encBits encNat := binary_sub' hn0 (const 1)
  let input : Word × (ℕ × ℕ) → Word := fun q => original (unframe q.1,q.2)
  have hInput : ComputableTidilyInPolyTime input (encPair encBits (encPair encNat encNat)) encBits :=
    hOriginal.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits (encPair encNat encNat))).prod
      (snd encBits (encPair encNat encNat)))
  let P := parametricGeneratorQueryData n bound boxBase generatorSampleBlock input
  have hP : ResultantCoefficientDataNative P :=
    parametric_generator_query_data_native n bound boxBase generatorSampleBlock input
      hn hBound hBox native_generator_sample_block hInput
  let b := parametricParameterBlock (n ∘ generatorQueryRoot) (generatorSampleBlock ∘ generatorQueryRoot)
  have hb : ComputableTidilyInPolyTime b encBits encNat :=
    native_parametric_parameter_block _ _ (hn.comp native_generator_query_root)
      (native_generator_sample_block.comp native_generator_query_root)
  obtain ⟨G,A,E,hGBits,hGHeight,hGPositive,hValue⟩ := dummy_parametric_generator_formula_evaluation P b hP hb
    F 18765 c d hFBits hFHeight hFPositive
  let source : Word × (ℕ × (ℕ × ℕ)) → Word := fun q => formulaNodeCode (generatorCoefficientWorkWord q) []
  have hNode : ComputableTidilyInPolyTime (fun w : Word => formulaNodeCode w []) encBits encBits :=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  refine ⟨G,A,E,source,hGBits,hGHeight,hGPositive,hNode.comp native_generator_coefficient_work_word,?_⟩
  intro r C B hOutput hValid hNoDiv hBpos k t v
  dsimp only
  have hNoDivFixed : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    cases g <;> try trivial
    exact hNoDiv _ hg
  let x := generatorSampleWord C [] B
  let w := generatorCoefficientWorkWord (x,(k.val,(t,v)))
  let D := 2^(C.gates.length+1)
  let H := fun j : Fin (r+1) => circuitPolynomials .rational C (Fin.cast hOutput.symm j)
  obtain ⟨hN0,hD,hSc⟩ := hMetadata (r+1) C [] B hValid
  have hN : n x=r := by change n0 x-1=r;rw [hN0];omega
  have hArity : r+1≤C.encode.length := by
    have h := output_count_le_encode C
    rw [hOutput] at h
    exact h
  have hLengths : r+(r+1)+1≤w.length ∧ 5≤w.length ∧ 3*r+1≤w.length := by
    simp only [w,x,generatorCoefficientWorkWord,coefficientSourceWorkWord,generatorSampleWord,
      List.length_append,length_frame]
    omega
  have hInputActual (j : Fin (r+1)) (a : ℕ) : rationalNodeValue F (input (x,(j.val,a)))=
      (H j).coeff (Finsupp.equivFunOnFinite.symm
        (fun i : Fin (r+1) => a/(D+2)^i.val%(D+2))) := by
    have h := hOriginalValue (r+1) C [] (Fin.cast hOutput.symm j) a hValid (by
      intro g hg
      cases g <;> try trivial
      exact hNoDiv _ hg) hArity
    simpa only [input,x,generatorSampleWord,unframe_frame_append,Fin.val_cast,H,D] using h
  have hHDegree (j : Fin (r+1)) : (H j).totalDegree≤D := by
    apply (divisionFree_circuitPolynomials_totalDegree_le .rational C hValid (by
      intro g hg
      cases g <;> try trivial
      exact hNoDiv _ hg) _).trans
    apply (outputFormalDegree_le_exponential C _).trans
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hRoot,hRow,hInner,hOuter⟩ := generator_coefficient_work_word_fields x k.val t v
  change generatorQueryRoot w=x at hRoot
  change generatorQueryRow w=k.val at hRow
  change generatorQueryInnerIndex w=t at hInner
  change generatorQueryOuterIndex w=v at hOuter
  have hRowP : P.row w=k.val := by
    dsimp only [P,parametricGeneratorQueryData,generatorCoefficientQueryData]
    exact hRow
  have hResult := parametric_generator_parameter_correctness_at_word n bound boxBase generatorSampleBlock input
    F x w r D B H hN hD (generator_sample_word_block C [] B) hBpos hRoot hLengths.1 hLengths.2.1
      hLengths.2.2 hHDegree hInputActual k hRowP
  have hGrid : P.gridPoint w=generatorQueryOuterIndex w/P.outerBase w := rfl
  have hDummy := dummy_parametric_formula_semantics P b w (rationalNodeValue F) _ hGrid hResult
  change rationalNodeValue G (encPair encBits (encList encNat) (w,[]))=_
  rw [hValue,hDummy]
  have hExponent : P.exponent w=t := by
    dsimp only [P,parametricGeneratorQueryData,generatorCoefficientQueryData]
    exact hInner
  have hInnerBase : P.innerBase w=D+2 := by
    dsimp only [P,parametricGeneratorQueryData,generatorCoefficientQueryData]
    rw [hRoot,hD]
  have hBoxActual : P.outerBase w=boxBase x := by
    dsimp only [P,parametricGeneratorQueryData,generatorCoefficientQueryData,Function.comp_apply]
    rw [hRoot]
  rw [hExponent,hInnerBase,hBoxActual,hOuter]

end APSCounting893.Main
end Component_74

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × (ℕ × ℕ)) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length≤2^polyBound c d z.length) ∧ RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat (encPair encNat encNat))) encBits ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit (r+1)) (B : ℕ) (hOutput : C.outputs.length=r+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 1≤B →
        ∀ (k : Fin (r+(r+1)+1)) (t v : ℕ),
          let x := (frame (C.encode++encodeList encodeInt [])++B.bits)
          let D := 2^(C.gates.length+1)
          let F := fun j : Fin (r+1) => ((MvPolynomial.renameEquiv ℚ (_root_.finSuccEquiv r)).trans (MvPolynomial.optionEquivRight ℚ (Fin r)))
            (circuitPolynomials .rational C (Fin.cast hOutput.symm j))
          let params : ℕ → Polynomial ℚ := fun j => Polynomial.X^(B^(j+1))
          let forms : Fin (r+(r+1)+1) →
              MvPolynomial (Fin (r+(r+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
            Fin.lastCases (auxiliaryHForm (fun j : Fin (r+1) => params (r+r+j.val)))
              (auxiliaryPerturbedEquation F (fun j => params j.val) (fun j => params (r+j.val)) (fun _ => D))
          rationalNodeValue G (source (x,(k.val,(t,v))))=
            (MvPolynomial.rename Fin.succ ((MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5))) (fun j : Fin 4 => MvPolynomial.X j.succ)) ((forms k).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin (r+(r+1)+1) => t/(D+2)^i.val%(D+2)))))).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin 6 => v/(boxBase x)^i.val%boxBase x)) := by
  exact parametric_circuit_coefficient_nodes_proof boxBase hBox

