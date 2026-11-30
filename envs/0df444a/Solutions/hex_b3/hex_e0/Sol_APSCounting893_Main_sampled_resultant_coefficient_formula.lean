-- Prove2me | solution 1 for APSCounting893.Main.sampled_resultant_coefficient_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:34:20.060594+00:00
-- url     : https://prove2.me/submissions/4e28f58c-ac0f-4b43-bd2e-f3365df76e7b

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Single
import Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
import Theorems.hex_e0.hex_5b.Thm_APSCounting893_Main_native_sampled_degree_metadata
import Theorems.hex_13.hex_fa.Thm_APSCounting893_Main_sampled_circuit_output_coefficient_nodes
import Theorems.hex_3a.hex_e5.Thm_APSCounting893_Main_specialized_resultant_input_coefficients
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
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def nativePowerConstantFormula (a E : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word:=.prod (E x) (fun _=>naturalConstantFormula a x)
lemma native_power_constant_formula_uniform (a E : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    UniformRationalFormulaFamily (nativePowerConstantFormula a E) :=
  uniform_rational_formula_prod E (fun q : Word × ℕ=>q.1) (naturalConstantFormula a)
    hE (fst encBits encNat) (natural_constant_formula_uniform a ha)
lemma native_power_constant_formula_value (a E : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (nativePowerConstantFormula a E x).eval v=(a x : ℚ)^(E x) := by
  simp only [nativePowerConstantFormula,eval,natural_constant_formula_value,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
lemma native_power_constant_formula_depth (a E : Word → ℕ) (x : Word) :
    (nativePowerConstantFormula a E x).depth ≤ 2 := by
  change Finset.univ.sup (fun _ : Fin (E x)=>(naturalConstantFormula a x).depth)+1 ≤ 2
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>natural_constant_formula_depth a x)) 1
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
end Component_13

section Component_14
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
end Component_14

section Component_15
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
end Component_15

section Component_16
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
end Component_16

section Component_17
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
noncomputable def coefficientGraphFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientGraphVariableFlag P) (fun _=>.one))
    (maskedRationalFormula (coefficientGraphCoefficientFlag P) (fun x=>.input (P.coefficient x)))
noncomputable def coefficientLineFirstFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientLineVariableFlag P) (fun _=>.one))
    (maskedRationalFormula (coefficientLineProjectionFlag P) (coefficientScalarFormula P (coefficientLineIndex P)))
noncomputable def coefficientLineDirectionFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  maskedRationalFormula (coefficientLineDirectionFlag P)
    (binaryRationalFormula true (coefficientScalarFormula P (fun x=>P.n x+coefficientLineIndex P x))
      (nativePowerConstantFormula P.gridPoint (fun x=>P.outerBase x*P.outerBase x)))
noncomputable def coefficientLineFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  coefficientSubtractFormula (coefficientLineFirstFormula P) (coefficientLineDirectionFormula P)
noncomputable def coefficientAffineFormula (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  if coefficientGraphFlag P x then coefficientGraphFormula P x else coefficientLineFormula P x
noncomputable def coefficientPerturbedFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  binaryRationalFormula false (maskedRationalFormula (coefficientHomogenizingFlag P) (coefficientAffineFormula P))
    (maskedRationalFormula (coefficientPerturbationFlag P) (naturalConstantFormula P.gridPoint))

def coefficientTermIndex (z : Word) : ℕ:=ofBits (dropFrame z)
lemma coefficient_term_index_native : ComputableTidilyInPolyTime coefficientTermIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
noncomputable def coefficientLinearBranch (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  let Q:=pullCoefficientData P unframe
  maskedRationalFormula (coefficientLinearFlag Q coefficientTermIndex)
    (coefficientScalarFormula Q (fun z=>Q.n z+Q.n z+coefficientTermIndex z))
noncomputable def coefficientQuadraticBranch (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  let Q:=pullCoefficientData P unframe
  maskedRationalFormula (coefficientQuadraticFlag Q coefficientTermIndex)
    (nativePowerConstantFormula Q.gridPoint (fun z=>Q.outerBase z*(coefficientTermIndex z+1)))
noncomputable def coefficientLinearSum (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (P.n x+1) (fun j=>coefficientLinearBranch P (differenceIndexWord (x,j.val)))
noncomputable def coefficientQuadraticSum (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (coefficientAffineCount P x) (fun j=>coefficientQuadraticBranch P (differenceIndexWord (x,j.val)))
noncomputable def coefficientLeadingFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  maskedRationalFormula (coefficientLeadingFlag P)
    (nativePowerConstantFormula P.gridPoint (fun x=>P.outerBase x*P.outerBase x*P.outerBase x))
noncomputable def coefficientSeparatingFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  binaryRationalFormula false (coefficientSubtractFormula (coefficientLeadingFormula P) (coefficientLinearSum P))
    (coefficientQuadraticSum P)
noncomputable def resultantInputCoefficientFormula (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  if coefficientLastFlag P x then coefficientSeparatingFormula P x else coefficientPerturbedFormula P x

lemma coefficient_graph_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientGraphFormula P):=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_graph_variable_flag_native P hP) uniform_rational_formula_one)
    (masked_rational_formula_uniform _ _ (coefficient_graph_coefficient_flag_native P hP)
      (uniform_native_input_formula P.coefficient hP.coefficient_native))
lemma coefficient_line_first_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLineFirstFormula P):=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_line_variable_flag_native P hP) uniform_rational_formula_one)
    (masked_rational_formula_uniform _ _ (coefficient_line_projection_flag_native P hP)
      (coefficient_scalar_formula_uniform P _ hP (coefficient_line_index_native P hP)))
lemma coefficient_line_direction_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLineDirectionFormula P):=
  masked_rational_formula_uniform _ _ (coefficient_line_direction_flag_native P hP)
    (binary_rational_formula_uniform true _ _
      (coefficient_scalar_formula_uniform P _ hP (binary_add' hP.n_native (coefficient_line_index_native P hP)))
      (native_power_constant_formula_uniform _ _ hP.gridPoint_native
        (binary_mul' hP.outerBase_native hP.outerBase_native)))
lemma coefficient_line_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLineFormula P):=
  coefficient_subtract_formula_uniform _ _ (coefficient_line_first_formula_uniform P hP)
    (coefficient_line_direction_formula_uniform P hP)
lemma coefficient_affine_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientAffineFormula P):=
  uniform_rational_formula_native_conditional _ (coefficient_graph_flag_native P hP) _ _
    (coefficient_graph_formula_uniform P hP) (coefficient_line_formula_uniform P hP)
lemma coefficient_perturbed_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientPerturbedFormula P):=
  binary_rational_formula_uniform false _ _
    (masked_rational_formula_uniform _ _ (coefficient_homogenizing_flag_native P hP)
      (coefficient_affine_formula_uniform P hP))
    (masked_rational_formula_uniform _ _ (coefficient_perturbation_flag_native P hP)
      (natural_constant_formula_uniform P.gridPoint hP.gridPoint_native))
lemma coefficient_linear_branch_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLinearBranch P) := by
  let Q:=pullCoefficientData P unframe
  have hQ:=pull_coefficient_data_native P unframe hP ComputableTidilyInPolyTime.unframe
  exact masked_rational_formula_uniform _ _ (coefficient_linear_flag_native Q _ hQ coefficient_term_index_native)
    (coefficient_scalar_formula_uniform Q _ hQ
      (binary_add' (binary_add' hQ.n_native hQ.n_native) coefficient_term_index_native))
lemma coefficient_quadratic_branch_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientQuadraticBranch P) := by
  let Q:=pullCoefficientData P unframe
  have hQ:=pull_coefficient_data_native P unframe hP ComputableTidilyInPolyTime.unframe
  exact masked_rational_formula_uniform _ _ (coefficient_quadratic_flag_native Q _ hQ coefficient_term_index_native)
    (native_power_constant_formula_uniform _ _ hQ.gridPoint_native
      (binary_mul' hQ.outerBase_native (binary_add' coefficient_term_index_native (const 1))))
lemma coefficient_linear_sum_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLinearSum P):=
  uniform_rational_formula_sum (fun x=>P.n x+1) differenceIndexWord (coefficientLinearBranch P)
    (binary_add' hP.n_native (const 1)) native_differenceIndexWord (coefficient_linear_branch_uniform P hP)
lemma coefficient_quadratic_sum_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientQuadraticSum P):=
  uniform_rational_formula_sum (coefficientAffineCount P) differenceIndexWord (coefficientQuadraticBranch P)
    (coefficient_affine_count_native P hP) native_differenceIndexWord (coefficient_quadratic_branch_uniform P hP)
lemma coefficient_leading_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLeadingFormula P):=
  masked_rational_formula_uniform _ _ (coefficient_leading_flag_native P hP)
    (native_power_constant_formula_uniform _ _ hP.gridPoint_native
      (binary_mul' (binary_mul' hP.outerBase_native hP.outerBase_native) hP.outerBase_native))
lemma coefficient_separating_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientSeparatingFormula P):=
  binary_rational_formula_uniform false _ _
    (coefficient_subtract_formula_uniform _ _ (coefficient_leading_formula_uniform P hP) (coefficient_linear_sum_uniform P hP))
    (coefficient_quadratic_sum_uniform P hP)
lemma resultant_input_coefficient_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (resultantInputCoefficientFormula P):=
  uniform_rational_formula_native_conditional _ (coefficient_last_flag_native P hP) _ _
    (coefficient_separating_formula_uniform P hP) (coefficient_perturbed_formula_uniform P hP)
end APSCounting893.Main
end Component_17

section Component_18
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
lemma coefficient_graph_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientGraphFormula P x).depth ≤ 3 :=
  coefficient_subtract_formula_depth _ _ 2
    (fun z=>(masked_one_formula_depth _ z).trans (by omega))
    (fun z=>Nat.add_le_add_right (masked_input_formula_depth _ _ z) 1) x
lemma coefficient_line_first_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientLineFirstFormula P x).depth ≤ 4 :=
  coefficient_subtract_formula_depth _ _ 3
    (fun z=>(masked_one_formula_depth _ z).trans (by omega))
    (fun z=>Nat.add_le_add_right (masked_rational_formula_depth _ _ 2 (by omega)
      (coefficient_scalar_formula_depth P _) z) 1) x
lemma coefficient_line_direction_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientLineDirectionFormula P x).depth ≤ 3 :=
  masked_rational_formula_depth _ _ 3 (by omega)
    (binary_rational_formula_depth true _ _ 2 (coefficient_scalar_formula_depth P _)
      (native_power_constant_formula_depth _ _)) x
lemma coefficient_line_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientLineFormula P x).depth ≤ 5 :=
  coefficient_subtract_formula_depth _ _ 4 (coefficient_line_first_formula_depth P)
    (fun z=>Nat.add_le_add_right (coefficient_line_direction_formula_depth P z) 1) x
lemma coefficient_affine_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientAffineFormula P x).depth ≤ 5 := by
  unfold coefficientAffineFormula
  split_ifs
  · exact (coefficient_graph_formula_depth P x).trans (by omega)
  · exact coefficient_line_formula_depth P x
lemma coefficient_perturbed_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientPerturbedFormula P x).depth ≤ 6 :=
  binary_rational_formula_depth false _ _ 5
    (masked_rational_formula_depth _ _ 5 (by omega) (coefficient_affine_formula_depth P))
    (fun z=>(masked_rational_formula_depth _ _ 1 le_rfl (natural_constant_formula_depth _) z).trans (by omega)) x
lemma coefficient_linear_branch_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientLinearBranch P x).depth ≤ 2 :=
  masked_rational_formula_depth _ _ 2 (by omega)
    (coefficient_scalar_formula_depth _ _) x
lemma coefficient_quadratic_branch_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientQuadraticBranch P x).depth ≤ 2 :=
  masked_rational_formula_depth _ _ 2 (by omega) (native_power_constant_formula_depth _ _) x
lemma coefficient_linear_sum_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientLinearSum P x).depth ≤ 3 := by
  change Finset.univ.sup (fun j : Fin (P.n x+1)=>
    (coefficientLinearBranch P (differenceIndexWord (x,j.val))).depth)+1 ≤ 3
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>coefficient_linear_branch_depth P _)) 1
lemma coefficient_quadratic_sum_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientQuadraticSum P x).depth ≤ 3 := by
  change Finset.univ.sup (fun j : Fin (coefficientAffineCount P x)=>
    (coefficientQuadraticBranch P (differenceIndexWord (x,j.val))).depth)+1 ≤ 3
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>coefficient_quadratic_branch_depth P _)) 1
lemma coefficient_leading_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientLeadingFormula P x).depth ≤ 2 :=
  masked_rational_formula_depth _ _ 2 (by omega) (native_power_constant_formula_depth _ _) x
lemma coefficient_separating_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (coefficientSeparatingFormula P x).depth ≤ 6 :=
  binary_rational_formula_depth false _ _ 5
    (coefficient_subtract_formula_depth _ _ 4
      (fun z=>(coefficient_leading_formula_depth P z).trans (by omega))
      (fun z=>Nat.add_le_add_right (coefficient_linear_sum_depth P z) 1))
    (fun z=>(coefficient_quadratic_sum_depth P z).trans (by omega)) x
lemma resultant_input_coefficient_formula_depth (P : ResultantCoefficientData) (x : Word) :
    (resultantInputCoefficientFormula P x).depth ≤ 6 := by
  unfold resultantInputCoefficientFormula
  split_ifs
  · exact coefficient_separating_formula_depth P x
  · exact coefficient_perturbed_formula_depth P x
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
noncomputable def coefficientSignedValue (P : ResultantCoefficientData) (x : Word) (i : ℕ) : ℚ:=
  if (P.scalar (x,i)).1 then -((P.scalar (x,i)).2 : ℚ) else ((P.scalar (x,i)).2 : ℚ)
lemma coefficient_scalar_formula_value (P : ResultantCoefficientData) (I : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (coefficientScalarFormula P I x).eval v=coefficientSignedValue P x (I x) :=
  signed_native_constant_formula_value _ _ x v
noncomputable def coefficientGraphValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  (if coefficientGraphVariableFlag P x then 1 else 0)-
    (if coefficientGraphCoefficientFlag P x then v (P.coefficient x) else 0)
noncomputable def coefficientLineValue (P : ResultantCoefficientData) (x : Word) : ℚ:=
  ((if coefficientLineVariableFlag P x then 1 else 0)-
    (if coefficientLineProjectionFlag P x then coefficientSignedValue P x (coefficientLineIndex P x) else 0))-
  (if coefficientLineDirectionFlag P x then
    coefficientSignedValue P x (P.n x+coefficientLineIndex P x)*
      (P.gridPoint x : ℚ)^(P.outerBase x*P.outerBase x) else 0)
noncomputable def coefficientAffineValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  if coefficientGraphFlag P x then coefficientGraphValue P x v else coefficientLineValue P x
noncomputable def coefficientLinearValue (P : ResultantCoefficientData) (x : Word) (j : ℕ) : ℚ:=
  if coefficientLinearFlag (pullCoefficientData P unframe) coefficientTermIndex (differenceIndexWord (x,j)) then
    coefficientSignedValue P x (P.n x+P.n x+j) else 0
noncomputable def coefficientQuadraticValue (P : ResultantCoefficientData) (x : Word) (j : ℕ) : ℚ:=
  if coefficientQuadraticFlag (pullCoefficientData P unframe) coefficientTermIndex (differenceIndexWord (x,j)) then
    (P.gridPoint x : ℚ)^(P.outerBase x*(j+1)) else 0
noncomputable def coefficientSeparatingValue (P : ResultantCoefficientData) (x : Word) : ℚ:=
  ((if coefficientLeadingFlag P x then (P.gridPoint x : ℚ)^(P.outerBase x*P.outerBase x*P.outerBase x) else 0)-
    ∑ j : Fin (P.n x+1),coefficientLinearValue P x j.val)+
    ∑ j : Fin (coefficientAffineCount P x),coefficientQuadraticValue P x j.val
noncomputable def coefficientPerturbedValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  (if coefficientHomogenizingFlag P x then coefficientAffineValue P x v else 0)+
    (if coefficientPerturbationFlag P x then (P.gridPoint x : ℚ) else 0)
noncomputable def resultantInputCoefficientValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  if coefficientLastFlag P x then coefficientSeparatingValue P x else coefficientPerturbedValue P x v
lemma coefficient_graph_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientGraphFormula P x).eval v=coefficientGraphValue P x v := by
  simp only [coefficientGraphFormula,coefficient_subtract_formula_value,masked_rational_formula_value,
    eval,coefficientGraphValue]
lemma coefficient_line_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientLineFormula P x).eval v=coefficientLineValue P x := by
  simp only [coefficientLineFormula,coefficientLineFirstFormula,coefficientLineDirectionFormula,
    coefficient_subtract_formula_value,masked_rational_formula_value,binary_rational_formula_mul_value,
    coefficient_scalar_formula_value,native_power_constant_formula_value,eval,coefficientLineValue]
lemma coefficient_affine_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientAffineFormula P x).eval v=coefficientAffineValue P x v := by
  unfold coefficientAffineFormula coefficientAffineValue
  split_ifs
  · exact coefficient_graph_formula_value P x v
  · exact coefficient_line_formula_value P x v
lemma coefficient_perturbed_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientPerturbedFormula P x).eval v=coefficientPerturbedValue P x v := by
  simp only [coefficientPerturbedFormula,binary_rational_formula_add_value,masked_rational_formula_value,
    coefficient_affine_formula_value,natural_constant_formula_value,coefficientPerturbedValue]
lemma coefficient_linear_branch_value (P : ResultantCoefficientData) (x : Word) (j : ℕ) (v : Word → ℚ) :
    (coefficientLinearBranch P (differenceIndexWord (x,j))).eval v=coefficientLinearValue P x j := by
  simp only [coefficientLinearBranch,masked_rational_formula_value,coefficient_scalar_formula_value,
    coefficientLinearValue,coefficientSignedValue,pullCoefficientData,coefficientTermIndex,
    Function.comp_apply,Function.comp_def,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rfl
lemma coefficient_quadratic_branch_value (P : ResultantCoefficientData) (x : Word) (j : ℕ) (v : Word → ℚ) :
    (coefficientQuadraticBranch P (differenceIndexWord (x,j))).eval v=coefficientQuadraticValue P x j := by
  simp only [coefficientQuadraticBranch,masked_rational_formula_value,native_power_constant_formula_value,
    coefficientQuadraticValue,pullCoefficientData,coefficientTermIndex,Function.comp_apply,
    Function.comp_def,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rfl
lemma coefficient_separating_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientSeparatingFormula P x).eval v=coefficientSeparatingValue P x := by
  simp only [coefficientSeparatingFormula,binary_rational_formula_add_value,coefficient_subtract_formula_value,
    coefficientLeadingFormula,masked_rational_formula_value,native_power_constant_formula_value,
    coefficientLinearSum,coefficientQuadraticSum,eval,coefficient_linear_branch_value,
    coefficient_quadratic_branch_value,coefficientSeparatingValue]
lemma resultant_input_coefficient_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (resultantInputCoefficientFormula P x).eval v=resultantInputCoefficientValue P x v := by
  unfold resultantInputCoefficientFormula resultantInputCoefficientValue
  split_ifs
  · exact coefficient_separating_formula_value P x v
  · exact coefficient_perturbed_formula_value P x v
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma resultant_coefficient_formula_evaluation (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) (F : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hPositive : RationalNodeDenominatorsPositive F) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        resultantInputCoefficientValue P x (rationalNodeValue F) := by
  have hMag:=native_rationalNodeMagnitude.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hSign:=native_rationalNodeSign.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hDen:=native_rationalNodeDenominator.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  obtain ⟨G,C,E,hGBits,hGHeight,hGPositive,hRetain,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F (resultantInputCoefficientFormula P)
      (fun q=>rationalNodeMagnitude q.2) (fun q=>rationalNodeSign q.2)
      (fun q=>rationalNodeDenominator q.2) 6 j c d hBits hHeight
      (fun _ i=>hPositive i) hMag hSign hDen
      (resultant_input_coefficient_formula_uniform P hP) (resultant_input_coefficient_formula_depth P)
  refine ⟨G,C,E,hGBits,hGHeight,hGPositive,?_⟩
  intro x
  rw [hValue]
  exact resultant_input_coefficient_formula_value P x (rationalNodeValue F)
end APSCounting893.Main
end Component_21

section Component_22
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
      ∀ i : ℕ,i < n x → A x/(B x)^(offset x+i)%B x=expected (x,i) := by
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
end Component_22

section Component_23
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
set_option allowUnsafeReducibility true in
attribute [local reducible] coefficientHomogeneousCount coefficientAffineCount
noncomputable def coefficientAuxiliaryPoint (P : ResultantCoefficientData) (x : Word) (i : Fin 4) : ℚ:=
  (P.gridPoint x : ℚ)^((P.outerBase x)^i.val)
lemma coefficient_auxiliary_point_zero (P : ResultantCoefficientData) (x : Word) :
    coefficientAuxiliaryPoint P x 0=(P.gridPoint x : ℚ) := by
  simp only [coefficientAuxiliaryPoint,Fin.val_zero,pow_zero,pow_one]
lemma coefficient_auxiliary_point_one_pow (P : ResultantCoefficientData) (x : Word) (j : ℕ) :
    coefficientAuxiliaryPoint P x 1^(j+1)=(P.gridPoint x : ℚ)^(P.outerBase x*(j+1)) := by
  simp only [coefficientAuxiliaryPoint,Fin.val_one,pow_one,pow_mul]
lemma coefficient_auxiliary_point_two (P : ResultantCoefficientData) (x : Word) :
    coefficientAuxiliaryPoint P x 2=(P.gridPoint x : ℚ)^(P.outerBase x*P.outerBase x) := by
  change (P.gridPoint x : ℚ)^((P.outerBase x)^2)=_
  rw [pow_two]
lemma coefficient_auxiliary_point_three (P : ResultantCoefficientData) (x : Word) :
    coefficientAuxiliaryPoint P x 3=(P.gridPoint x : ℚ)^(P.outerBase x*P.outerBase x*P.outerBase x) := by
  change (P.gridPoint x : ℚ)^((P.outerBase x)^3)=_
  rw [pow_succ,pow_two]
lemma coefficient_separating_value_correct (P : ResultantCoefficientData) (x : Word)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) :
    coefficientSeparatingValue P x=
      (MvPolynomial.map (MvPolynomial.eval (coefficientAuxiliaryPoint P x))
        (auxiliaryHForm (fun j : Fin (P.n x+1)=>coefficientSignedValue P x (P.n x+P.n x+j.val)))).coeff
        (coefficientHomogeneousVector P x) := by
  classical
  have hCoefficient:=(specialized_resultant_input_coefficients
    (fun _ : Fin (P.n x+1)=>(0 : MvPolynomial (Fin (P.n x)) ℚ)) (fun _=>0) (fun _=>0)
    (fun j=>coefficientSignedValue P x (P.n x+P.n x+j.val)) (fun _=>0)
    (coefficientAuxiliaryPoint P x)).2 (coefficientHomogeneousVector P x)
  rw [hCoefficient]
  simp only [coefficientSeparatingValue,coefficientLinearValue,coefficientQuadraticValue,
    coefficient_leading_flag_correct P x hLen,coefficient_indexed_linear_flag_correct P x hLen,
    coefficient_indexed_quadratic_flag_correct P x hLen,coefficient_auxiliary_point_three,
    coefficient_auxiliary_point_one_pow]
lemma coefficient_affine_graph_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (j : Fin (P.n x+1))
    (hRow : P.row x=j.val) :
    coefficientAffineValue P x v=
      (if Finsupp.single (j.natAdd (P.n x)) 1=coefficientAffineVector P x then 1 else 0)-
      (if ∀ k : Fin (P.n x+1),coefficientAffineVector P x (k.natAdd (P.n x))=0
        then v (P.coefficient x) else 0) := by
  have hGraph : coefficientGraphFlag P x=true:=by
    simp only [coefficientGraphFlag,hRow,decide_eq_true_eq]
    exact j.isLt
  simp only [coefficientAffineValue,hGraph,Bool.true_eq,if_true,coefficientGraphValue,
    coefficient_graph_variable_flag_correct P x hLen j hRow,
    coefficient_graph_coefficient_flag_correct P x hLen]
lemma coefficient_affine_line_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length) (j : Fin (P.n x))
    (hRow : P.row x=P.n x+1+j.val) :
    coefficientAffineValue P x v=
      (if Finsupp.single (j.castSucc.natAdd (P.n x)) 1=coefficientAffineVector P x then 1 else 0)-
      (if Finsupp.single ((Fin.last (P.n x)).natAdd (P.n x)) 1=coefficientAffineVector P x
        then coefficientSignedValue P x j.val else 0)-
      (if 0=coefficientAffineVector P x then
        coefficientSignedValue P x (P.n x+j.val)*coefficientAuxiliaryPoint P x 2 else 0) := by
  have hGraph : coefficientGraphFlag P x=false:=by
    simp only [coefficientGraphFlag,hRow,decide_eq_false_iff_not]
    omega
  have hIndex : coefficientLineIndex P x=j.val:=by
    unfold coefficientLineIndex
    rw [hRow]
    omega
  simp only [coefficientAffineValue,hGraph,Bool.false_eq_true,if_false,coefficientLineValue,
    coefficient_line_variable_flag_correct P x hLen j hRow,
    coefficient_line_projection_flag_correct P x hLen,
    coefficient_line_direction_flag_correct P x hLen,hIndex,coefficient_auxiliary_point_two]
lemma coefficient_affine_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length)
    (F : Fin (P.n x+1) → MvPolynomial (Fin (P.n x)) ℚ)
    (hInput : ∀ j : Fin (P.n x+1),P.row x=j.val →
      v (P.coefficient x)=(F j).coeff (coefficientOriginalVector P x))
    (i : Fin (coefficientAffineCount P x)) (hRow : P.row x=i.val) :
    coefficientAffineValue P x v=
      Fin.addCases
        (fun j : Fin (P.n x+1)=>
          (if Finsupp.single (j.natAdd (P.n x)) 1=coefficientAffineVector P x then 1 else 0)-
          (if ∀ k : Fin (P.n x+1),coefficientAffineVector P x (k.natAdd (P.n x))=0
            then (F j).coeff (coefficientOriginalVector P x) else 0))
        (fun j : Fin (P.n x)=>
          (if Finsupp.single (j.castSucc.natAdd (P.n x)) 1=coefficientAffineVector P x then 1 else 0)-
          (if Finsupp.single ((Fin.last (P.n x)).natAdd (P.n x)) 1=coefficientAffineVector P x
            then coefficientSignedValue P x j.val else 0)-
          (if 0=coefficientAffineVector P x then
            coefficientSignedValue P x (P.n x+j.val)*coefficientAuxiliaryPoint P x 2 else 0))
        (Fin.cast (Nat.add_comm _ _) i) := by
  generalize hq : Fin.cast (Nat.add_comm (P.n x) (P.n x+1)) i=q
  revert hq
  refine Fin.addCases (fun j hq=>?_) (fun j hq=>?_) q
  · have hVal:=congrArg Fin.val hq
    simp only [Fin.val_cast,Fin.val_castAdd] at hVal
    have hRowJ : P.row x=j.val:=hRow.trans hVal
    simp only [Fin.addCases_left]
    rw [coefficient_affine_graph_value_correct P x v hLen j hRowJ,hInput j hRowJ]
  · have hVal:=congrArg Fin.val hq
    simp only [Fin.val_cast,Fin.val_natAdd] at hVal
    have hRowJ : P.row x=P.n x+1+j.val:=hRow.trans hVal
    simp only [Fin.addCases_right]
    exact coefficient_affine_line_value_correct P x v hLen j hRowJ
lemma coefficient_perturbed_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length)
    (F : Fin (P.n x+1) → MvPolynomial (Fin (P.n x)) ℚ)
    (hInput : ∀ j : Fin (P.n x+1),P.row x=j.val →
      v (P.coefficient x)=(F j).coeff (coefficientOriginalVector P x))
    (degrees : Fin (coefficientAffineCount P x) → ℕ)
    (i : Fin (coefficientAffineCount P x)) (hRow : P.row x=i.val) (hDegree : P.degree x=degrees i) :
    coefficientPerturbedValue P x v=
      (MvPolynomial.map (MvPolynomial.eval (coefficientAuxiliaryPoint P x))
        (auxiliaryPerturbedEquation F (fun j=>coefficientSignedValue P x j.val)
          (fun j=>coefficientSignedValue P x (P.n x+j.val)) degrees i)).coeff
        (coefficientHomogeneousVector P x) := by
  classical
  have hCoefficient:=(specialized_resultant_input_coefficients F
    (fun j=>coefficientSignedValue P x j.val) (fun j=>coefficientSignedValue P x (P.n x+j.val))
    (fun _=>0) degrees (coefficientAuxiliaryPoint P x)).1 i
    (coefficientHomogeneousVector P x) (coefficientAffineVector P x) (coefficientOriginalVector P x)
    (fun _=>rfl) (fun _=>rfl)
  rw [hCoefficient]
  simp only [coefficientPerturbedValue,coefficient_homogenizing_flag_correct P x hLen,
    coefficient_perturbation_flag_correct P x hLen i hRow,hDegree,coefficient_auxiliary_point_zero]
  rw [coefficient_affine_value_correct P x v hLen F hInput i hRow]
lemma resultant_input_coefficient_value_correct (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ)
    (hLen : coefficientHomogeneousCount P x ≤ x.length)
    (F : Fin (P.n x+1) → MvPolynomial (Fin (P.n x)) ℚ)
    (hInput : ∀ j : Fin (P.n x+1),P.row x=j.val →
      v (P.coefficient x)=(F j).coeff (coefficientOriginalVector P x))
    (degrees : Fin (coefficientAffineCount P x) → ℕ)
    (k : Fin (coefficientHomogeneousCount P x)) (hRow : P.row x=k.val)
    (hDegree : P.degree x=Fin.lastCases 2 degrees k) :
    resultantInputCoefficientValue P x v=
      (MvPolynomial.map (MvPolynomial.eval (coefficientAuxiliaryPoint P x))
        (Fin.lastCases
          (auxiliaryHForm (fun j : Fin (P.n x+1)=>coefficientSignedValue P x (P.n x+P.n x+j.val)))
          (auxiliaryPerturbedEquation F (fun j=>coefficientSignedValue P x j.val)
            (fun j=>coefficientSignedValue P x (P.n x+j.val)) degrees) k)).coeff
        (coefficientHomogeneousVector P x) := by
  revert hRow hDegree
  refine Fin.lastCases (fun hRow hDegree=>?_) (fun i hRow hDegree=>?_) k
  · have hLast : coefficientLastFlag P x=true:=by
      simp only [coefficientLastFlag,Fin.val_last] at hRow ⊢
      exact decide_eq_true hRow
    simp only [resultantInputCoefficientValue,hLast,if_true,Fin.lastCases_last]
    exact coefficient_separating_value_correct P x hLen
  · have hLast : coefficientLastFlag P x=false:=by
      simp only [coefficientLastFlag,decide_eq_false_iff_not]
      have hi:=i.isLt
      simp only [Fin.val_castSucc] at hRow
      omega
    simp only [Fin.lastCases_castSucc] at hDegree ⊢
    simp only [resultantInputCoefficientValue,hLast,if_false]
    exact coefficient_perturbed_value_correct P x v hLen F hInput degrees i hRow hDegree
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def resultantCoefficientSemanticSpec (P : ResultantCoefficientData) (x : Word)
    (v : Word → ℚ) (n : ℕ) : Prop:=
  ∀ (F : Fin (n+1) → MvPolynomial (Fin n) ℚ)
    (degrees : Fin (n+(n+1)) → ℕ) (k : Fin (n+(n+1)+1)),
    n+(n+1)+1 ≤ x.length → P.row x=k.val → P.degree x=Fin.lastCases 2 degrees k →
    (∀ j : Fin (n+1),P.row x=j.val → v (P.coefficient x)=
      (F j).coeff (Finsupp.equivFunOnFinite.symm
        (fun i : Fin n=>P.exponent x/(P.innerBase x)^(i.val+1)%P.innerBase x))) →
    resultantInputCoefficientValue P x v=
      (MvPolynomial.map (MvPolynomial.eval (coefficientAuxiliaryPoint P x))
        (Fin.lastCases
          (auxiliaryHForm (fun j : Fin (n+1)=>coefficientSignedValue P x (n+n+j.val)))
          (auxiliaryPerturbedEquation F (fun j=>coefficientSignedValue P x j.val)
            (fun j=>coefficientSignedValue P x (n+j.val)) degrees) k)).coeff
        (Finsupp.equivFunOnFinite.symm
          (fun i : Fin (n+(n+1)+1)=>P.exponent x/(P.innerBase x)^i.val%P.innerBase x))
lemma resultant_coefficient_semantic_spec (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    resultantCoefficientSemanticSpec P x v (P.n x) := by
  intro F degrees k hLen hRow hDegree hInput
  have hOriginal : coefficientOriginalVector P x=
      Finsupp.equivFunOnFinite.symm
        (fun i : Fin (P.n x)=>P.exponent x/(P.innerBase x)^(i.val+1)%P.innerBase x) := by
    rfl
  exact resultant_input_coefficient_value_correct P x v hLen F
    (by simpa only [hOriginal] using hInput) degrees k hRow hDegree
lemma resultant_coefficient_semantic_spec_of_dimension (P : ResultantCoefficientData) (x : Word)
    (v : Word → ℚ) (n : ℕ) (hn : P.n x=n) : resultantCoefficientSemanticSpec P x v n:=
  Eq.mp (congrArg (resultantCoefficientSemanticSpec P x v) hn)
    (resultant_coefficient_semantic_spec P x v)
end APSCounting893.Main
end Component_24

section Component_25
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
end Component_25

section Component_26
set_option autoImplicit false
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
end Component_26

section Component_27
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
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def sampledCoefficientRoot (w : Word) : Word:=unframe (coefficientSourceRoot w)
def sampledCoefficientGrid (w : Word) : ℕ:=ofBits (dropFrame (coefficientSourceRoot w))+1
lemma sampled_coefficient_root_native : ComputableTidilyInPolyTime sampledCoefficientRoot encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp native_coefficientSourceRoot
lemma sampled_coefficient_grid_native : ComputableTidilyInPolyTime sampledCoefficientGrid encBits encNat:=
  binary_add' (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp native_coefficientSourceRoot)) (const 1)

def sampledCoefficientParameters (n bound K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ) : ResultantCoefficientData where
  n:=fun w=>n (sampledCoefficientRoot w)
  row:=coefficientSourceRow
  degree:=fun w=>degree (sampledCoefficientRoot w,coefficientSourceRow w)
  innerBase:=fun w=>bound (sampledCoefficientRoot w)+2
  exponent:=coefficientSourceIndex
  outerBase:=fun w=>K (sampledCoefficientRoot w)
  gridPoint:=sampledCoefficientGrid
  coefficient:=fun w=>source (sampledCoefficientRoot w,
    (coefficientSourceRow w,coefficientSourceIndex w/(bound (sampledCoefficientRoot w)+2)))
  scalar:=fun q=>scalar (sampledCoefficientRoot q.1,q.2)
lemma sampled_coefficient_parameters_native (n bound K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hBound : ComputableTidilyInPolyTime bound encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits)
    (hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat)) :
    ResultantCoefficientDataNative (sampledCoefficientParameters n bound K degree source scalar) := by
  have hRoot:=sampled_coefficient_root_native
  have hBase:=binary_add' (hBound.comp hRoot) (const 2)
  have hIndex:=binary_div' native_coefficientSourceIndex hBase
  exact ⟨hn.comp hRoot,native_coefficientSourceRow,hDegree.comp (hRoot.prod native_coefficientSourceRow),
    hBase,native_coefficientSourceIndex,hK.comp hRoot,sampled_coefficient_grid_native,
    hSource.comp (hRoot.prod (native_coefficientSourceRow.prod hIndex)),
    hScalar.comp ((hRoot.comp (fst encBits encNat)).prod (snd encBits encNat))⟩

def sampledCoefficientWorkWord (x : Word) (a k t : ℕ) : Word:=
  coefficientSourceWorkWord (frame x++a.bits,(k,t))
lemma sampled_coefficient_work_fields (x : Word) (a k t : ℕ) :
    sampledCoefficientRoot (sampledCoefficientWorkWord x a k t)=x ∧
    coefficientSourceRow (sampledCoefficientWorkWord x a k t)=k ∧
    coefficientSourceIndex (sampledCoefficientWorkWord x a k t)=t ∧
    sampledCoefficientGrid (sampledCoefficientWorkWord x a k t)=a+1 ∧
    x.length ≤ (sampledCoefficientWorkWord x a k t).length := by
  simp only [sampledCoefficientWorkWord,coefficientSourceWorkWord,sampledCoefficientRoot,
    sampledCoefficientGrid,coefficientSourceRoot,coefficientSourceRow,coefficientSourceIndex,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,
    List.length_append,length_frame,true_and]
  omega
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma sampled_signed_scalar_value (z : ℤ) :
    (if decide (z < 0) then -(z.natAbs : ℚ) else (z.natAbs : ℚ))=(z : ℚ) := by
  simp only [decide_eq_true_eq]
  by_cases hz : z < 0
  · rw [if_pos hz]
    exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hz.le).symm
  · rw [if_neg hz]
    have hz0 : (z.natAbs : ℤ)=z:=Int.natAbs_of_nonneg (by omega : 0 ≤ z)
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ=>(a : ℚ)) hz0
lemma sampled_coefficient_original_input_value
    (n bound K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (input : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ) (F : Word → ℕ)
    (I : ReducedCircuit) (theta : SampleTuple I) (x : Word)
    (hBoundActual : bound (x)=2^(I.C.gates.length+1))
    (hInputValue : ∀ (j : Fin (I.n+1)) (t : ℕ),
      let B:=2^(I.C.gates.length+1)+2
      rationalNodeValue F (input (x,(j.val,t)))=
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)).coeff
          (Finsupp.equivFunOnFinite.symm (fun i : Fin I.n=>t/B^i.val%B)))
    (a : ℕ) (k : Fin (I.n+(I.n+1)+1)) (t : ℕ) :
    let P:=sampledCoefficientParameters n bound K degree input scalar
    let w:=sampledCoefficientWorkWord (x) a k.val t
    ∀ j : Fin (I.n+1),P.row w=j.val →
      rationalNodeValue F (P.coefficient w)=
      (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)).coeff
        (Finsupp.equivFunOnFinite.symm
          (fun i : Fin I.n=>P.exponent w/(P.innerBase w)^(i.val+1)%P.innerBase w)) := by
  dsimp only
  let P:=sampledCoefficientParameters n bound K degree input scalar
  let w:=sampledCoefficientWorkWord x a k.val t
  obtain ⟨hRoot,hRow,hIndex,hGrid,hWorkLength⟩:=sampled_coefficient_work_fields x a k.val t
  change sampledCoefficientRoot w=x at hRoot
  change coefficientSourceRow w=k.val at hRow
  change coefficientSourceIndex w=t at hIndex
  change sampledCoefficientGrid w=a+1 at hGrid
  change x.length ≤ w.length at hWorkLength
  intro j hJ
  dsimp only [sampledCoefficientParameters] at hJ
  change rationalNodeValue F (input (sampledCoefficientRoot w,
    (coefficientSourceRow w,coefficientSourceIndex w/(bound (sampledCoefficientRoot w)+2))))=_
  rw [hRoot,hIndex,hRow]
  have hKJ : k.val=j.val:=hRow.symm.trans hJ
  conv_lhs => rw [hKJ]
  have hCoef:=hInputValue j (t/(2^(I.C.gates.length+1)+2))
  dsimp only at hCoef
  rw [hBoundActual]
  convert hCoef using 2
  apply congrArg Finsupp.equivFunOnFinite.symm
  funext i
  symm
  change t/(2^(I.C.gates.length+1)+2)/(2^(I.C.gates.length+1)+2)^i.val%
    (2^(I.C.gates.length+1)+2)=
    P.exponent w/(P.innerBase w)^(i.val+1)%P.innerBase w
  change _=coefficientSourceIndex w/(bound (sampledCoefficientRoot w)+2)^(i.val+1)%
    (bound (sampledCoefficientRoot w)+2)
  rw [hIndex,hRoot,hBoundActual,Nat.div_div_eq_div_mul,
    pow_succ (2^(I.C.gates.length+1)+2) i.val,
    Nat.mul_comm (2^(I.C.gates.length+1)+2) ((2^(I.C.gates.length+1)+2)^i.val)]
lemma sampled_coefficient_parameter_correctness
    (n bound K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (input : Word × (ℕ × ℕ) → Word) (scalar : Word × ℕ → Bool × ℕ) (F : Word → ℕ)
    (I : ReducedCircuit) (theta : SampleTuple I)
    (hMetadata : n (encodeSample I theta)=I.n ∧
      bound (encodeSample I theta)=2^(I.C.gates.length+1) ∧
      I.n+(I.n+1)+1 ≤ (encodeSample I theta).length ∧
      (∀ k : Fin (I.n+(I.n+1)),degree (encodeSample I theta,k.val)=I.homogenizingDegrees k) ∧
      degree (encodeSample I theta,I.n+(I.n+1))=2)
    (hScalarValue : ∀ j : Fin (I.n+I.n+(I.n+1)),
      scalar (encodeSample I theta,j.val)=(decide (theta j < 0),(theta j).natAbs))
    (hInputValue : ∀ (j : Fin (I.n+1)) (t : ℕ),
      let B:=2^(I.C.gates.length+1)+2
      rationalNodeValue F (input (encodeSample I theta,(j.val,t)))=
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)).coeff
          (Finsupp.equivFunOnFinite.symm (fun i : Fin I.n=>t/B^i.val%B)))
    (a : ℕ) (k : Fin (I.n+(I.n+1)+1)) (t : ℕ) :
        let x:=encodeSample I theta
        let B:=2^(I.C.gates.length+1)+2
        let v : Fin 4 → ℚ:=fun i=>((a+1 : ℕ) : ℚ)^((K x)^i.val)
        let s:=rationalSampleCoordinates I theta
        let forms : Fin (I.n+(I.n+1)+1) → MvPolynomial (Fin (I.n+(I.n+1)+1)) (MvPolynomial (Fin 4) ℚ):=Fin.lastCases (auxiliaryHForm s.2.2)
          (auxiliaryPerturbedEquation
            (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
            s.1 s.2.1 I.homogenizingDegrees)
        resultantInputCoefficientValue (sampledCoefficientParameters n bound K degree input scalar)
          (sampledCoefficientWorkWord x a k.val t) (rationalNodeValue F)=
          (MvPolynomial.map (MvPolynomial.eval v) (forms k)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin (I.n+(I.n+1)+1)=>t/B^i.val%B)) := by
  dsimp only
  generalize hx : encodeSample I theta=x at *
  let P:=sampledCoefficientParameters n bound K degree input scalar
  let w:=sampledCoefficientWorkWord x a k.val t
  obtain ⟨hRoot,hRow,hIndex,hGrid,hWorkLength⟩:=sampled_coefficient_work_fields x a k.val t
  change sampledCoefficientRoot w=x at hRoot
  change coefficientSourceRow w=k.val at hRow
  change coefficientSourceIndex w=t at hIndex
  change sampledCoefficientGrid w=a+1 at hGrid
  change x.length ≤ w.length at hWorkLength
  obtain ⟨hnActual,hBoundActual,hLength,hDegrees,hLastDegree⟩:=hMetadata
  change n x=I.n at hnActual
  change bound x=2^(I.C.gates.length+1) at hBoundActual
  have hnW : P.n w=I.n:=by
    change n (sampledCoefficientRoot w)=I.n
    rw [hRoot,hnActual]
  have hRowW : P.row w=k.val:=by
    dsimp only [P,sampledCoefficientParameters]
    exact hRow
  have hDegreeW : P.degree w=Fin.lastCases 2 I.homogenizingDegrees k:=by
    change degree (sampledCoefficientRoot w,coefficientSourceRow w)=_
    rw [hRoot,hRow]
    refine Fin.lastCases ?_ (fun j=>?_) k
    · simpa only [Fin.val_last,Fin.lastCases_last] using hLastDegree
    · simpa only [Fin.val_castSucc,Fin.lastCases_castSucc] using hDegrees j
  have hSigned (j : Fin (I.n+I.n+(I.n+1))) : coefficientSignedValue P w j.val=(theta j : ℚ):=by
    change (if (scalar (sampledCoefficientRoot w,j.val)).1 then
      -((scalar (sampledCoefficientRoot w,j.val)).2 : ℚ) else ((scalar (sampledCoefficientRoot w,j.val)).2 : ℚ))=_
    rw [hRoot,hScalarValue j]
    exact sampled_signed_scalar_value (theta j)
  have hC : (fun j : Fin I.n=>coefficientSignedValue P w j.val)=(rationalSampleCoordinates I theta).1:=by
    funext j
    exact hSigned ((j.castAdd I.n).castAdd (I.n+1))
  have hAlpha : (fun j : Fin I.n=>coefficientSignedValue P w (I.n+j.val))=
      (rationalSampleCoordinates I theta).2.1:=by
    funext j
    exact hSigned ((j.natAdd I.n).castAdd (I.n+1))
  have hLambda : (fun j : Fin (I.n+1)=>coefficientSignedValue P w (I.n+I.n+j.val))=
      (rationalSampleCoordinates I theta).2.2:=by
    funext j
    exact hSigned (j.natAdd (I.n+I.n))
  have hPoint : coefficientAuxiliaryPoint P w=
      (fun i : Fin 4=>((a+1 : ℕ) : ℚ)^((K x)^i.val)):=by
    funext i
    change (sampledCoefficientGrid w : ℚ)^((K (sampledCoefficientRoot w))^i.val)=_
    rw [hGrid,hRoot]
  have hInputActual:=sampled_coefficient_original_input_value n bound K degree input scalar F I theta x
    hBoundActual hInputValue a k t
  have hSem:=resultant_coefficient_semantic_spec_of_dimension P w (rationalNodeValue F) I.n hnW
  have hResult:=hSem
    (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
    I.homogenizingDegrees k (hLength.trans hWorkLength) hRowW hDegreeW hInputActual
  rw [hC,hAlpha,hLambda,hPoint] at hResult
  have hExponent : (Finsupp.equivFunOnFinite.symm
      (fun i : Fin (I.n+(I.n+1)+1)=>P.exponent w/(P.innerBase w)^i.val%P.innerBase w))=
      Finsupp.equivFunOnFinite.symm
        (fun i : Fin (I.n+(I.n+1)+1)=>t/(2^(I.C.gates.length+1)+2)^i.val%(2^(I.C.gates.length+1)+2)):=by
    apply congrArg Finsupp.equivFunOnFinite.symm
    funext i
    change coefficientSourceIndex w/(bound (sampledCoefficientRoot w)+2)^i.val%
      (bound (sampledCoefficientRoot w)+2)=_
    rw [hIndex,hRoot,hBoundActual]
  rw [hExponent] at hResult
  exact hResult
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_sampled_scalar_data :
    ∃ scalar : Word × ℕ → Bool × ℕ,
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I)
        (j : Fin (I.n+I.n+(I.n+1))),
        scalar (encodeSample I theta,j.val)=(decide (theta j < 0),(theta j).natAbs) := by
  obtain ⟨data,hData,hValue⟩:=native_sampled_circuit_input_data
  let scalar : Word × ℕ → Bool × ℕ:=fun q=>((data q.1).2[q.2]?).getD (false,0)
  have hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat):=
    listGetD_binary (encA:=encPair encBool encNat) (false,0)
      (hData.comp (fst encBits encNat)).snd' (snd encBits encNat)
  refine ⟨scalar,hScalar,?_⟩
  intro I theta j
  dsimp only [scalar,encodeSample]
  rw [hValue I.n I.C (List.ofFn theta) I.valid]
  have hEntry : (List.ofFn theta)[j.val]?=some (theta j) := by
    rw [List.getElem?_ofFn,dif_pos j.isLt]
  change (((List.ofFn theta).map (fun z : ℤ=>(decide (z < 0),z.natAbs)))[j.val]?).getD (false,0)=_
  simp only [List.getElem?_map,hEntry,Option.map_some,Option.getD_some]
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma sampled_resultant_coefficient_formula_proof (K : Word → ℕ)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (a : ℕ)
        (k : Fin (I.n+(I.n+1)+1)) (t : ℕ),
        let x:=encodeSample I theta
        let B:=2^(I.C.gates.length+1)+2
        let v : Fin 4 → ℚ:=fun i=>((a+1 : ℕ) : ℚ)^((K x)^i.val)
        let s:=rationalSampleCoordinates I theta
        let forms : Fin (I.n+(I.n+1)+1) → MvPolynomial (Fin (I.n+(I.n+1)+1)) (MvPolynomial (Fin 4) ℚ):=Fin.lastCases (auxiliaryHForm s.2.2)
          (auxiliaryPerturbedEquation
            (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
            s.1 s.2.1 I.homogenizingDegrees)
        rationalNodeValue G (source (frame x++a.bits,(k.val,t)))=
          (MvPolynomial.map (MvPolynomial.eval v) (forms k)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin (I.n+(I.n+1)+1)=>t/B^i.val%B)) := by
  obtain ⟨F,c,d,input,hFBits,hFHeight,hFPositive,hInput,hInputValue⟩:=sampled_circuit_output_coefficient_nodes
  obtain ⟨n,bound,degree,hn,hBound,hDegree,hMetadata⟩:=native_sampled_degree_metadata
  obtain ⟨scalar,hScalar,hScalarValue⟩:=native_sampled_scalar_data
  let P:=sampledCoefficientParameters n bound K degree input scalar
  have hP : ResultantCoefficientDataNative P:=
    sampled_coefficient_parameters_native n bound K degree input scalar hn hBound hK hDegree hInput hScalar
  obtain ⟨G,C,E,hGBits,hGHeight,hGPositive,hValue⟩:=
    resultant_coefficient_formula_evaluation P hP F 18765 c d hFBits hFHeight hFPositive
  let source : Word × (ℕ × ℕ) → Word:=fun q=>formulaNodeCode (coefficientSourceWorkWord q) []
  have hNode : ComputableTidilyInPolyTime (fun w : Word=>formulaNodeCode w []) encBits encBits:=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  refine ⟨G,C,E,source,hGBits,hGHeight,hGPositive,hNode.comp native_coefficientSourceWorkWord,?_⟩
  intro I theta a k t
  change rationalNodeValue G (encPair encBits (encList encNat)
    (sampledCoefficientWorkWord (encodeSample I theta) a k.val t,[]))=_
  rw [hValue]
  exact sampled_coefficient_parameter_correctness n bound K degree input scalar F I theta
    (hMetadata I theta) (hScalarValue I theta) (hInputValue I theta) a k t
end APSCounting893.Main
end Component_32

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (K : Word → ℕ)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (a : ℕ)
        (k : Fin (I.n+(I.n+1)+1)) (t : ℕ),
        let x:=encodeSample I theta
        let B:=2^(I.C.gates.length+1)+2
        let v : Fin 4 → ℚ:=fun i=>((a+1 : ℕ) : ℚ)^((K x)^i.val)
        let s:=rationalSampleCoordinates I theta
        let forms : Fin (I.n+(I.n+1)+1) → MvPolynomial (Fin (I.n+(I.n+1)+1)) (MvPolynomial (Fin 4) ℚ):=Fin.lastCases (auxiliaryHForm s.2.2)
          (auxiliaryPerturbedEquation
            (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
            s.1 s.2.1 I.homogenizingDegrees)
        rationalNodeValue G (source (frame x++a.bits,(k.val,t)))=
          (MvPolynomial.map (MvPolynomial.eval v) (forms k)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin (I.n+(I.n+1)+1)=>t/B^i.val%B)) := by
  exact sampled_resultant_coefficient_formula_proof K hK
