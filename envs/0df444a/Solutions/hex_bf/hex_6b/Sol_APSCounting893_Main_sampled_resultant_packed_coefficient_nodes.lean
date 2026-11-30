-- Prove2me | solution 1 for APSCounting893.Main.sampled_resultant_packed_coefficient_nodes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:38:58.242263+00:00
-- url     : https://prove2.me/submissions/c13c7342-8e99-47d7-b19f-da72cd2cf882

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_d6.hex_41.Thm_APSCounting893_Main_multivariate_coefficient_access_with_retained_oracle
import Theorems.hex_5e.hex_1e.Thm_APSCounting893_Main_sampled_resultant_degree_bound
import Theorems.hex_ab.hex_c9.Thm_APSCounting893_Main_sampled_resultant_grid_evaluation
import Theorems.hex_ed.hex_b4.Thm_APSCounting893_Main_sampled_resultant_rational_model
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0 < (encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length ≤ (gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length ≤ C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length ≤ C.encode.length := by
  have hh : C.outputs.length ≤ (C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1 ≤ I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma integer_list_count_le_encoding (xs : List ℤ) : xs.length ≤ (encodeList encodeInt xs).length := by
  have hh : xs.length ≤ (xs.flatMap encodeInt).length:=by
    induction xs with
    | nil=>rfl
    | cons z zs ih=>
      have hz : 0 < (encodeInt z).length:=by simp [encodeInt]
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [encodeList,List.length_append]
  omega
lemma sampled_input_dimension_length (I : ReducedCircuit) (theta : SampleTuple I) :
    I.n+(I.n+1)+1 ≤ (encodeSample I theta).length := by
  have hC:=I.dimension_le_encode
  have hTheta:=integer_list_count_le_encoding (List.ofFn theta)
  simp only [List.length_ofFn] at hTheta
  simp only [encodeSample,List.length_append]
  omega
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def sampledResultantCoefficientRadix (x : Word) : ℕ:=2^polyBound 32 2 x.length+1
lemma native_sampled_resultant_coefficient_radix :
    ComputableTidilyInPolyTime sampledResultantCoefficientRadix encBits encNat:=
  binary_add' (binary_two_pow.comp ((native_polyBound_unary 32 2).comp length_bits)) (const 1)
lemma sampled_resultant_coefficient_radix_positive (x : Word) : 0 < sampledResultantCoefficientRadix x:=by
  exact Nat.zero_lt_succ _
lemma sampled_resultant_coefficient_radix_bound (I : ReducedCircuit) (theta : SampleTuple I)
    (e : Fin 4 →₀ ℕ) (he : e∈(rationalSampledResultant I theta).support) (i : Fin 4) :
    e i < sampledResultantCoefficientRadix (encodeSample I theta) := by
  classical
  have hMap:=(sampled_resultant_rational_model I theta).1
  have hCoeff : (sampledResultant I theta).coeff e≠0:=by
    rw [←hMap,MvPolynomial.coeff_map]
    exact (map_ne_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2
      (MvPolynomial.mem_support_iff.mp he)
  have hSupport:=MvPolynomial.mem_support_iff.mpr hCoeff
  have hCoordinate : e i ≤ (sampledResultant I theta).totalDegree:=
    (MvPolynomial.le_degreeOf_of_mem_support i hSupport).trans (MvPolynomial.degreeOf_le_totalDegree _ i)
  obtain ⟨hDegree,hBound⟩:=sampled_resultant_degree_bound I theta
  have hLength : I.C.encode.length ≤ (encodeSample I theta).length:=by
    simp only [encodeSample,List.length_append]
    omega
  have hClock : polyBound 32 2 I.C.encode.length ≤ polyBound 32 2 (encodeSample I theta).length:=by
    unfold polyBound
    exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right hLength 1) 2)
  exact Nat.lt_succ_of_le ((hCoordinate.trans (hDegree.trans hBound)).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hClock))
end APSCounting893.Main
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def packedCoefficientAddress (B : Word → ℕ) : Word → ℕ:=
  boundedBinarySum (fun _=>4) (fun q=>shiftedBoxDigit B (fun z=>ofBits (dropFrame z)) (fun _=>0) q*
    boundedKroneckerPower (q.1,(B q.1,q.2)))
lemma native_packed_coefficient_address (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (packedCoefficientAddress B) encBits encNat:=
  native_boundedBinarySum _ _ (const 4)
    (binary_mul'
      (native_shiftedBoxDigit B (fun z=>ofBits (dropFrame z)) (fun _=>0) hB
        (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0))
      (native_boundedKroneckerPower.comp ((fst encBits encNat).prod
        ((hB.comp (fst encBits encNat)).prod (snd encBits encNat)))))
lemma packed_coefficient_address_correct (B : Word → ℕ) (x : Word) (hLen : 4 ≤ x.length) :
    packedCoefficientAddress B x=
      ∑ i : Fin 4,(ofBits (dropFrame x)/(B x)^i.val%B x)*(B x)^i.val := by
  rw [packedCoefficientAddress,boundedBinarySum_of_le _ _ x hLen]
  apply Finset.sum_congr rfl
  intro i hi
  rw [shiftedBoxDigit_correct B (fun z=>ofBits (dropFrame z)) (fun _=>0) x i.val (by omega),
    boundedKroneckerPower_of_le x (B x) i.val (by omega),zero_add]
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
lemma sampled_resultant_packed_coefficient_nodes_proof :
    ∃ (G : Word → ℕ) (c d : ℕ) (node : Word → Word),
      AtCHLevel 497866 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (t : ℕ),
        let x:=encodeSample I theta
        let B:=2^polyBound 32 2 x.length+1
        rationalNodeValue G (node (frame x++t.bits))=
          (rationalSampledResultant I theta).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin 4=>t/B^i.val%B)) := by
  obtain ⟨F,c,d,grid,hFBits,hFHeight,hFPositive,hGrid,hGridValue⟩:=
    sampled_resultant_grid_evaluation sampledResultantCoefficientRadix native_sampled_resultant_coefficient_radix
  let B : Word → ℕ:=sampledResultantCoefficientRadix ∘ unframe
  let V : Word × ℕ → Word:=fun q=>grid (frame (unframe q.1)++q.2.bits)
  have hB : ComputableTidilyInPolyTime B encBits encNat:=
    native_sampled_resultant_coefficient_radix.comp ComputableTidilyInPolyTime.unframe
  have hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits:=
    hGrid.comp (bitsAppend ((bitsFrame encBits).comp
      (ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat))) (natBits.comp (snd encBits encNat)))
  obtain ⟨G,C,D,hGBits,hGHeight,hGPositive,hRetain,hValue⟩:=
    multivariate_coefficient_access_with_retained_oracle F V (fun _=>4) B (packedCoefficientAddress B)
      487915 c d hFBits hFHeight hFPositive hV (const 4) hB (native_packed_coefficient_address B hB)
  let node : Word → Word:=fun z=>formulaNodeCode z []
  have hNode : ComputableTidilyInPolyTime node encBits encBits:=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  refine ⟨G,C,D,node,hGBits,hGHeight,hGPositive,hNode,?_⟩
  intro I theta t
  dsimp only
  let x:=encodeSample I theta
  let z:=frame x++t.bits
  let p:=rationalSampledResultant I theta
  let e : Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm
    (fun i : Fin 4=>ofBits (dropFrame z)/(B z)^i.val%B z)
  have hRoot : unframe z=x:=unframe_frame_append x t.bits
  have hBase : B z=sampledResultantCoefficientRadix x:=by
    change sampledResultantCoefficientRadix (unframe z)=_
    rw [hRoot]
  have hPositive : 0 < B z:=by rw [hBase];exact sampled_resultant_coefficient_radix_positive x
  have hSampleLength:=sampled_input_dimension_length I theta
  change I.n+(I.n+1)+1 ≤ x.length at hSampleLength
  have hLen : 4 ≤ z.length:=by
    simp only [z,List.length_append,length_frame]
    have hn:=I.positive
    omega
  have hSupport : ∀ a∈p.support,∀ i,a i < B z:=by
    intro a ha i
    rw [hBase]
    exact sampled_resultant_coefficient_radix_bound I theta a ha i
  have he : ∀ i,e i < B z:=by
    intro i
    exact Nat.mod_lt _ hPositive
  have hIndex : packedCoefficientAddress B z=∑ i : Fin 4,e i*(B z)^i.val:=
    packed_coefficient_address_correct B z hLen
  have hValues : ∀ a : Fin ((B z)^4+1),rationalNodeValue F (V (z,a.val))=
      MvPolynomial.eval (fun i : Fin 4=>((a.val : ℚ)+1)^((B z)^i.val)) p:=by
    intro a
    simp only [V,B,Function.comp_apply,hRoot]
    simpa only [Nat.cast_add,Nat.cast_one] using hGridValue I theta a.val
  have hAnswer:=hValue z p e hLen hPositive hSupport he hIndex hValues
  simpa only [e,B,z,node,formulaNodeCode,x,p,Function.comp_apply,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,sampledResultantCoefficientRadix] using hAnswer
end APSCounting893.Main
end Component_10

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (G : Word → ℕ) (c d : ℕ) (node : Word → Word),
      AtCHLevel 497866 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (t : ℕ),
        let x:=encodeSample I theta
        let B:=2^polyBound 32 2 x.length+1
        rationalNodeValue G (node (frame x++t.bits))=
          (rationalSampledResultant I theta).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin 4=>t/B^i.val%B)) := by
  exact sampled_resultant_packed_coefficient_nodes_proof
