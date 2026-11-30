-- Prove2me | solution 1 for APSCounting893.Main.determinant_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T22:29:05.705435+00:00
-- url     : https://prove2.me/submissions/e30d40cb-49d7-4d49-bda4-e77ec1a0ef4e

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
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
def determinantTupleCount (n : Word → ℕ) (x : Word) : ℕ:=
  boundedKroneckerPower (x,(n x,n x))
def determinantTupleDigit (n : Word → ℕ) (x : Word) (t i : ℕ) : ℕ:=
  (t/boundedKroneckerPower (x,(n x,i)))%(n x)
lemma native_determinantTupleCount (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantTupleCount n) encBits encNat :=
  (native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod (hn.prod hn))).of_enc_eq (fun _=>rfl)
lemma native_determinantTupleDigit (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>determinantTupleDigit n q.1 q.2.1 q.2.2)
      (encPair encBits (encPair encNat encNat)) encNat := by
  have hi:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hN:=hn.comp hi.fst'
  have hPower:=native_boundedKroneckerPower.comp (hi.fst'.prod (hN.prod hi.snd'.snd'))
  exact (binary_mod' (binary_div' hi.snd'.fst' hPower) hN).of_enc_eq (fun _=>rfl)
lemma determinantTupleCount_correct (n : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    determinantTupleCount n x=(n x)^(n x) := boundedKroneckerPower_of_le _ _ _ hn
lemma determinantTupleDigit_correct (n : Word → ℕ) (x : Word) (t i : ℕ) (hi : i ≤ x.length) :
    determinantTupleDigit n x t i=t/(n x)^i%(n x) := by
  unfold determinantTupleDigit
  rw [boundedKroneckerPower_of_le _ _ _ hi]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def determinantInputChoose (n : Word → ℕ) (p : Word × Word) : Bool :=
  if n p.1=0 then true else decide (ofBits (dropFrame p.2) < n p.1*n p.1)
def determinantInputConstant (n : Word → ℕ) (p : Word × Word) : Bool × (ℕ × ℕ) :=
  let N:=n p.1
  let t:=ofBits (unframe p.2)
  let q:=ofBits (dropFrame p.2)
  let i:=q/N
  let j:=q%N
  let a:=determinantTupleDigit n p.1 t i
  let b:=determinantTupleDigit n p.1 t j
  if N=0 then (false,(1,1))
  else if i < j then (decide (b < a),((b-a)+(a-b),j-i))
  else (false,(1,1))
def determinantEntrySource (n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word)
    (p : Word × Word) : Word :=
  let N:=n p.1
  let t:=ofBits (unframe p.2)
  let q:=ofBits (dropFrame p.2)
  let i:=(q-N*N)%N
  if N=0 then [] else entry (p.1,(i,determinantTupleDigit n p.1 t i))
lemma native_determinantInputChoose (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantInputChoose n) (encPair encBits encBits) encBool := by
  have hN:=hn.comp (fst encBits encBits)
  have hQ:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp (snd encBits encBits))
  exact ((decide_eq' hN (const 0)).cond (const true) (binary_lt' hQ (binary_mul' hN hN))).of_enc_eq (fun p=>by simp [determinantInputChoose,Function.comp_apply])
lemma native_determinantInputConstant (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantInputConstant n) (encPair encBits encBits)
      (encPair encBool (encPair encNat encNat)) := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have hN:=hn.comp hx
  have hT:=bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hi)
  have hQ:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hi)
  have hI:=binary_div' hQ hN
  have hJ:=binary_mod' hQ hN
  have hA:= (native_determinantTupleDigit n hn).comp (hx.prod (hT.prod hI))
  have hB:= (native_determinantTupleDigit n hn).comp (hx.prod (hT.prod hJ))
  have hC:=(binary_lt' hB hA).prod
    ((binary_add' (binary_sub' hB hA) (binary_sub' hA hB)).prod (binary_sub' hJ hI))
  have hOne:=const (encIn:=encPair encBits encBits) (encMid:=encPair encBool (encPair encNat encNat)) (false,((1 : ℕ),(1 : ℕ)))
  exact ((decide_eq' hN (const 0)).cond hOne ((binary_lt' hI hJ).cond hC hOne)).of_enc_eq (fun p=>by simp [determinantInputConstant,Function.comp_apply])
lemma native_determinantEntrySource (n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (determinantEntrySource n entry) (encPair encBits encBits) encBits := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have hN:=hn.comp hx
  have hT:=bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hi)
  have hQ:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hi)
  have hI:=binary_mod' (binary_sub' hQ (binary_mul' hN hN)) hN
  have hJ:=(native_determinantTupleDigit n hn).comp (hx.prod (hT.prod hI))
  exact ((decide_eq' hN (const 0)).cond (const ([] : Word))
    (hEntry.comp (hx.prod (hI.prod hJ)))).of_enc_eq (fun p=>by simp [determinantEntrySource,Function.comp_apply])
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def determinantConstantNaturalTable (n : Word → ℕ) (z : Word) : ℕ :=
  let p:=(unframe (unframe z),dropFrame (unframe z))
  let c:=determinantInputConstant n p
  let field:=ofBits (dropFrame z)
  if field=0 then c.2.1 else if field=1 then if c.1 then 1 else 0 else c.2.2
def determinantConstantFieldWord (q : Word × Word) (field : ℕ) : Word :=
  frame (frame q.1++q.2)++field.bits
lemma native_determinantConstantNaturalTable (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantConstantNaturalTable n) encBits encNat := by
  have hu:=ComputableTidilyInPolyTime.unframe
  have hp:=(hu.comp hu).prod (ComputableTidilyInPolyTime.dropFrame.comp hu)
  have hc:=(native_determinantInputConstant n hn).comp hp
  have hf:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  exact (ite_decide (decide_eq' hf (const 0)) hc.snd'.fst'
    (ite_decide (decide_eq' hf (const 1)) (hc.fst'.cond (const 1) (const 0))
      hc.snd'.snd')).of_enc_eq (fun _=>rfl)
lemma native_determinantConstantFieldWord (field : ℕ) :
    ComputableTidilyInPolyTime (fun q : Word × Word=>determinantConstantFieldWord q field)
      (encPair encBits encBits) encBits :=
  bitsAppend ((bitsFrame encBits).comp
    (bitsAppend ((bitsFrame encBits).comp (fst encBits encBits)) (snd encBits encBits))) (const field.bits)
lemma determinantConstantNaturalTable_mag (n : Word → ℕ) (q : Word × Word) :
    determinantConstantNaturalTable n (determinantConstantFieldWord q 0)=
      (determinantInputConstant n q).2.1 := by
  simp only [determinantConstantNaturalTable,determinantConstantFieldWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,ite_true]
lemma determinantConstantNaturalTable_sign (n : Word → ℕ) (q : Word × Word) :
    determinantConstantNaturalTable n (determinantConstantFieldWord q 1)=
      if (determinantInputConstant n q).1 then 1 else 0 := by
  simp only [determinantConstantNaturalTable,determinantConstantFieldWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,ite_true,Nat.one_ne_zero,ite_false]
lemma determinantConstantNaturalTable_den (n : Word → ℕ) (q : Word × Word) :
    determinantConstantNaturalTable n (determinantConstantFieldWord q 2)=
      (determinantInputConstant n q).2.2 := by
  simp only [determinantConstantNaturalTable,determinantConstantFieldWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,
    show (2 : ℕ)≠0 by decide,show (2 : ℕ)≠1 by decide,ite_false]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma determinantInputConstant_den_positive (n : Word → ℕ) (p : Word × Word) :
    0 < (determinantInputConstant n p).2.2 := by
  unfold determinantInputConstant
  dsimp only
  split_ifs <;> simp_all
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
def explicitRationalPair (r : Bool × (ℕ × ℕ)) : RationalPair :=
  (if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ),r.2.2)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def augmentedRationalInputs (rho : Word → RationalPair) (choose : Word × Word → Bool)
    (f : Word × Word → Word) (r : Word × Word → Bool × (ℕ × ℕ)) (x i : Word) : RationalPair :=
  if choose (x,i) then explicitRationalPair (r (x,i)) else rho (f (x,i))
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma RationalPair.height_pos (p : RationalPair) (hp : 0 < p.2) : 0 < p.height := by
  exact lt_of_lt_of_le hp (le_max_right _ _)

lemma RationalPair.add_den_pos (p q : RationalPair) (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (p.add q).2 := Nat.mul_pos hp hq
lemma RationalPair.mul_den_pos (p q : RationalPair) (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (p.mul q).2 := Nat.mul_pos hp hq
lemma RationalPair.inv_den_pos (p : RationalPair) : 0 < p.inv.2 := by
  unfold RationalPair.inv
  split_ifs with h
  · decide
  · exact Int.natAbs_pos.mpr h

lemma RationalPair.add_value (p q : RationalPair) (hp : 0 < p.2) (hq : 0 < q.2) :
    (p.add q).value=p.value+q.value := by
  simp only [value,add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hp0 : (p.2 : ℚ)≠0 := by exact_mod_cast hp.ne'
  have hq0 : (q.2 : ℚ)≠0 := by exact_mod_cast hq.ne'
  field_simp
  <;> ring

lemma RationalPair.mul_value (p q : RationalPair) : (p.mul q).value=p.value*q.value := by
  simp only [value,mul,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

lemma RationalPair.neg_value (p : RationalPair) : p.neg.value= -p.value := by simp only [value,neg,Int.cast_neg,neg_div]

lemma RationalPair.inv_value (p : RationalPair) : p.inv.value=p.value⁻¹ := by
  by_cases hn : p.1=0
  · simp [inv,value,hn]
  · have ha : (p.1.natAbs : ℚ)≠0 := by exact_mod_cast (Int.natAbs_pos.mpr hn).ne'
    have hs : p.1.sign*(p.1.natAbs : ℤ)=p.1 := Int.sign_mul_natAbs p.1
    have hsq : (p.1.sign : ℚ)*(p.1.natAbs : ℚ)=(p.1 : ℚ) := by
      simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hs
    have hsign : (p.1.sign : ℚ)^2=1 := by
      rcases lt_trichotomy p.1 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · exact (hn h).elim
      · simp [Int.sign_eq_one_of_pos h]
    simp only [inv,hn,ite_false,value,Int.cast_mul,Int.cast_natCast,inv_div]
    rw [←hsq]
    have hsn : (p.1.sign : ℚ)≠0 := by intro h;rw [h,zero_pow (by decide)] at hsign;norm_num at hsign
    field_simp [ha,hsn]
    nlinarith [hsign]

lemma RationalPair.height_add (p q : RationalPair) : (p.add q).height ≤ 2*p.height*q.height := by
  have hp1:=le_max_left p.1.natAbs p.2
  have hp2:=le_max_right p.1.natAbs p.2
  have hq1:=le_max_left q.1.natAbs q.2
  have hq2:=le_max_right q.1.natAbs q.2
  have hn:=Int.natAbs_add_le (p.1*(q.2 : ℤ)) (q.1*(p.2 : ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  apply max_le
  · change (p.1*(q.2 : ℤ)+q.1*(p.2 : ℤ)).natAbs ≤ _
    apply hn.trans
    change _ ≤ 2*max p.1.natAbs p.2*max q.1.natAbs q.2
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · change p.2*q.2 ≤ _
    change _ ≤ 2*max p.1.natAbs p.2*max q.1.natAbs q.2
    nlinarith [Nat.mul_le_mul hp2 hq2]

lemma RationalPair.height_mul (p q : RationalPair) : (p.mul q).height ≤ p.height*q.height := by
  change max (p.1*q.1).natAbs (p.2*q.2) ≤ _
  rw [Int.natAbs_mul]
  exact max_le (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

lemma RationalPair.height_neg (p : RationalPair) : p.neg.height=p.height := by simp [height,neg]

lemma RationalPair.height_inv (p : RationalPair) (hp : 0 < p.2) : p.inv.height ≤ p.height := by
  unfold inv
  split_ifs with hn
  · change max 0 1 ≤ max _ p.2
    simp only [max_eq_right (Nat.zero_le 1)]
    exact le_trans hp (le_max_right _ _)
  · change max (p.1.sign*(p.2 : ℤ)).natAbs p.1.natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have hs : p.1.sign.natAbs ≤ 1 := by
      rcases lt_trichotomy p.1 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · exact (hn h).elim
      · simp [Int.sign_eq_one_of_pos h]
    apply max_le
    · calc
        p.1.sign.natAbs*p.2 ≤ 1*p.2 := Nat.mul_le_mul_right p.2 hs
        _ = p.2 := one_mul _
        _ ≤ p.height := le_max_right _ _
    · exact le_max_left _ _

end APSCounting893.Main
end Component_7

section Component_8

end Component_8

section Component_9

end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def rationalNodeRepresentation (F : Word → ℕ) (u : Word) : RationalPair :=
  (if (F (rationalNodeSign u)).testBit 0 then -(F (rationalNodeMagnitude u) : ℤ)
    else (F (rationalNodeMagnitude u) : ℤ),F (rationalNodeDenominator u))
lemma rationalNodeRepresentation_value (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).value=rationalNodeValue F u := by
  unfold rationalNodeRepresentation RationalPair.value rationalNodeValue
  split_ifs <;> simp
lemma rationalNodeRepresentation_numAbs (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).1.natAbs=F (rationalNodeMagnitude u) := by
  unfold rationalNodeRepresentation
  split_ifs <;> simp
lemma rationalNodeRepresentation_negative (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).1 < 0 ↔
      (F (rationalNodeSign u)).testBit 0=true ∧ 0 < F (rationalNodeMagnitude u) := by
  unfold rationalNodeRepresentation
  cases h : (F (rationalNodeSign u)).testBit 0 <;> simp [h]
lemma rationalNodeRepresentation_den (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).2=F (rationalNodeDenominator u) := rfl
end APSCounting893.Main
end Component_10

section Component_11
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
  by
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact ((hHead.comp bitsTail).cond (bitsTail.comp (bitsTail.comp bitsTail))
    (bitsTail.comp bitsTail)).of_enc_eq (fun _=>rfl)

lemma rational_small_sign_value (q a d : ℕ) (hq : q < 2) :
    ((-1 : ℚ)^q*(a : ℚ))/(d : ℚ)=
      (if q.testBit 0 then -(a : ℚ) else (a : ℚ))/(d : ℚ) := by
  obtain rfl|rfl : q=0 ∨ q=1 := by omega
  · simp
  · simp
lemma rationalNodeValue_of_small_sign (F : Word → ℕ) (u : Word)
    (h : F (rationalNodeSign u) < 2) :
    rationalNodeValue F u=((-1 : ℚ)^(F (rationalNodeSign u))*(F (rationalNodeMagnitude u) : ℚ))/
      (F (rationalNodeDenominator u) : ℚ) :=
  (rational_small_sign_value _ _ _ h).symm
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rationalNaturalFieldAddress (field : ℕ) (u : Word) : Word :=
  if field=0 then rationalNodeMagnitude u else if field=1 then rationalNodeSign u else rationalNodeDenominator u
lemma native_rationalNaturalFieldAddress (field : ℕ) :
    ComputableTidilyInPolyTime (rationalNaturalFieldAddress field) encBits encBits := by
  unfold rationalNaturalFieldAddress
  split_ifs
  · exact native_rationalNodeMagnitude
  · exact native_rationalNodeSign
  · exact native_rationalNodeDenominator
def retainedDeterminantInputWord (n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word)
    (field : ℕ) (q : Word × Word) : Word :=
  if determinantInputChoose n q then false::determinantConstantFieldWord q field
  else true::rationalNaturalFieldAddress field (determinantEntrySource n entry q)
lemma native_retainedDeterminantInputWord (n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word)
    (field : ℕ) (hn : ComputableTidilyInPolyTime n encBits encNat)
    (he : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (retainedDeterminantInputWord n entry field)
      (encPair encBits encBits) encBits :=
  ((native_determinantInputChoose n hn).cond
    (bitsCons (const false) (native_determinantConstantFieldWord field))
    (bitsCons (const true) ((native_rationalNaturalFieldAddress field).comp
      (native_determinantEntrySource n entry hn he)))).of_enc_eq (fun _=>rfl)
lemma retained_determinant_input_positive (F H n : Word → ℕ)
    (entry : Word × (ℕ × ℕ) → Word)
    (hOld : ∀ x,H (true::x)=F x)
    (hNew : ∀ x,H (false::x)=determinantConstantNaturalTable n x)
    (hF : RationalNodeDenominatorsPositive F) :
    ∀ x i,0 < H (retainedDeterminantInputWord n entry 2 (x,i)) := by
  intro x i
  unfold retainedDeterminantInputWord
  split_ifs
  · rw [hNew,determinantConstantNaturalTable_den]
    exact determinantInputConstant_den_positive n (x,i)
  · rw [hOld]
    exact hF _
lemma retained_determinant_input_value (F H n : Word → ℕ)
    (entry : Word × (ℕ × ℕ) → Word)
    (hOld : ∀ x,H (true::x)=F x)
    (hNew : ∀ x,H (false::x)=determinantConstantNaturalTable n x) (x i : Word) :
    (if (H (retainedDeterminantInputWord n entry 1 (x,i))).testBit 0 then
      -(H (retainedDeterminantInputWord n entry 0 (x,i)) : ℚ)
      else (H (retainedDeterminantInputWord n entry 0 (x,i)) : ℚ))/
      (H (retainedDeterminantInputWord n entry 2 (x,i)) : ℚ)=
    (augmentedRationalInputs (rationalNodeRepresentation F) (determinantInputChoose n)
      (determinantEntrySource n entry) (determinantInputConstant n) x i).value := by
  unfold retainedDeterminantInputWord augmentedRationalInputs
  by_cases h : determinantInputChoose n (x,i)=true
  · simp only [h,ite_true,hNew,determinantConstantNaturalTable_mag,determinantConstantNaturalTable_sign,
      determinantConstantNaturalTable_den]
    unfold explicitRationalPair RationalPair.value
    cases hb : (determinantInputConstant n (x,i)).1 <;>
      simp [hb]
  · simp only [h,Bool.false_eq_true,ite_false,hOld]
    change rationalNodeValue F (determinantEntrySource n entry (x,i))=
      (rationalNodeRepresentation F (determinantEntrySource n entry (x,i))).value
    exact (rationalNodeRepresentation_value F _).symm
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n < w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false < w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1 ≤ p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1 ≤ p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w < t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w < t}=
      lowBits s '' {n : ℕ | n < t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n < t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n < t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w < 2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t ≤ ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w < t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t ≤ ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t ≤ 2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w < t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w < 2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_20

section Component_21

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_21

section Component_22

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ)) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] fun u =>
    (phi u).elim [true,false] fun v => [false,false]++naturalBitQuery v.1 v.2

lemma native_mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat))) :
    ComputableTidilyInPolyTime (mappedNaturalBitQuery phi) encBits encBits := by
  let encI := encPair encBits encNat
  have hv := snd encI encI
  have htarget := bitsAppend (const [false,false]) (bitsAppend
    ((bitsFrame encBits).comp hv.fst') (native_graph_encodeNat.comp hv.snd'))
  have hinner := optionElimWithInput
    (body:=fun (_ : Word × ℕ) (v : Word × ℕ) => [false,false]++naturalBitQuery v.1 v.2)
    hphi (const [true,false]) htarget
  have hbody := hinner.comp (snd encBits encI)
  exact optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => (phi u).elim [true,false]
      (fun v => [false,false]++naturalBitQuery v.1 v.2))
    native_parseNaturalBitQuery (const [true,false]) hbody

lemma mappedNaturalBitQuery_correct (F G : Word → ℕ)
    (phi : Word × ℕ → Option (Word × ℕ))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2))
    (z : Word) :
    NaturalBitLanguage G z ↔ taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z) := by
  have hi (u : Word × ℕ) :
      taggedOracle (NaturalBitLanguage F)
        ((phi u).elim [true,false] (fun v => [false,false]++naturalBitQuery v.1 v.2)) ↔
          (G u.1).testBit u.2=true := by
    rw [hbits]
    cases hm : phi u with
    | none => simp [taggedOracle]
    | some v => simp only [Option.elim_some,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  unfold mappedNaturalBitQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,iff_false]
    rintro ⟨x,q,hz,hbit⟩
    rw [hz,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hi u]
    have hz := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [hz,naturalBitQuery_correct]

lemma AtCHLevel.natural_bit_map {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat)))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2)) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (mappedNaturalBitQuery phi)
    (native_mappedNaturalBitQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (mappedNaturalBitQuery_correct F G phi hbits z).symm
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def bitOracleTransformQuery (phi : Word × ℕ → Word) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] phi

lemma native_bitOracleTransformQuery (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (bitOracleTransformQuery phi) encBits encBits := by
  have hh := hphi.comp (snd encBits (encPair encBits encNat))
  exact (optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => phi u)
    native_parseNaturalBitQuery (const [true,false]) hh).of_enc_eq
      (fun z => by unfold bitOracleTransformQuery;rfl)

lemma bitOracleTransformQuery_correct (F G : Word → ℕ) (phi : Word × ℕ → Word)
    (hbits : ∀ x k,taggedOracle (NaturalBitLanguage F) (phi (x,k)) ↔ (G x).testBit k=true)
    (z : Word) :
    taggedOracle (NaturalBitLanguage F) (bitOracleTransformQuery phi z) ↔ NaturalBitLanguage G z := by
  unfold bitOracleTransformQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hbits]
    have he := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [he,naturalBitQuery_correct]

lemma AtCHLevel.native_bit_oracle_transform {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits)
    (hbits : ∀ x k,taggedOracle (NaturalBitLanguage F) (phi (x,k)) ↔ (G x).testBit k=true) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (bitOracleTransformQuery phi)
    (native_bitOracleTransformQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (bitOracleTransformQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (bitOracleTransformQuery_correct F G phi hbits z)
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def carriedNativeBitData (F G : Word → ℕ) (z : Word) : ℕ :=
  if z.headD false then F z.tail else G z.tail
def carriedNativeBitQuery (bit : Word × ℕ → Bool) (q : Word × ℕ) : Word :=
  if q.1.headD false then [false,false]++naturalBitQuery q.1.tail q.2
  else [true,bit (q.1.tail,q.2)]
lemma native_carriedNativeBitQuery (bit : Word × ℕ → Bool)
    (hBit : ComputableTidilyInPolyTime bit (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (carriedNativeBitQuery bit) (encPair encBits encNat) encBits := by
  have hi:=id' (encIn:=encPair encBits encNat)
  have hx:=bitsTail.comp hi.fst'
  have hq:=bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hi.snd'))
  have hb:=hBit.comp (hx.prod hi.snd')
  have hc:=bitsCons (const true) (bitsCons hb (const ([] : Word)))
  have hm:=(headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
  exact (hm.cond hq hc).of_enc_eq (fun _=>rfl)
lemma carriedNativeBitQuery_correct (F G : Word → ℕ) (bit : Word × ℕ → Bool)
    (hBit : ∀ x k,bit (x,k)=(G x).testBit k) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (carriedNativeBitQuery bit (x,k)) ↔
      (carriedNativeBitData F G x).testBit k=true := by
  unfold carriedNativeBitQuery carriedNativeBitData
  by_cases hm : x.headD false=true
  · simp only [hm,ite_true,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  · simp only [Bool.eq_false_iff.mpr hm,Bool.false_eq_true,ite_false,taggedOracle,hBit]
lemma AtCHLevel.carried_native_bit_data {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (G : Word → ℕ) (bit : Word × ℕ → Bool)
    (hNative : ComputableTidilyInPolyTime bit (encPair encBits encNat) encBool)
    (hBit : ∀ x k,bit (x,k)=(G x).testBit k) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedNativeBitData F G)) :=
  hF.native_bit_oracle_transform (carriedNativeBitQuery bit)
    (native_carriedNativeBitQuery bit hNative) (carriedNativeBitQuery_correct F G bit hBit)
lemma carriedNativeBitData_height (F G : Word → ℕ) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hG : ∀ x,(G x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ z,(carriedNativeBitData F G z).bits.length ≤ 2^polyBound c d z.length := by
  intro z
  have hClock : polyBound c d z.tail.length ≤ polyBound c d z.length :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by simp only [List.length_tail];omega) d)
  unfold carriedNativeBitData
  split_ifs
  · exact (hF _).trans (Nat.pow_le_pow_right (by decide) hClock)
  · exact (hG _).trans (Nat.pow_le_pow_right (by decide) hClock)
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main
lemma natural_height_enlarge (c d C E L : ℕ) (hc : c ≤ C) (hd : d ≤ E) :
    2^polyBound c d L ≤ 2^polyBound C E L :=
  Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd))
lemma carriedNativeBitData_two_heights (F G : Word → ℕ) (c d u v : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hG : ∀ x,(G x).bits.length ≤ 2^polyBound u v x.length) :
    ∀ z,(carriedNativeBitData F G z).bits.length ≤ 2^polyBound (c+u) (d+v) z.length := by
  apply carriedNativeBitData_height
  · intro x
    exact (hF x).trans (natural_height_enlarge c d (c+u) (d+v) x.length (by omega) (by omega))
  · intro x
    exact (hG x).trans (natural_height_enlarge u v (c+u) (d+v) x.length (by omega) (by omega))
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma adjoin_native_natural_data (F N : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ∃ (H : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+2) (NaturalBitLanguage H) ∧
      (∀ x,(H x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,H (true::x)=F x) ∧ ∀ x,H (false::x)=N x := by
  have hi:=id' (encIn:=encPair encBits encNat)
  have hBit:=native_binary_bit_read.comp ((hN.comp hi.fst').prod hi.snd')
  have hH:=hBits.carried_native_bit_data N (fun q=>(N q.1).testBit q.2) hBit (fun _ _=>rfl)
  obtain ⟨u,v,hBound⟩:=hN.polyBounded_length.exists_le
  have hNHeight : ∀ x,(N x).bits.length ≤ 2^polyBound u v x.length := by
    intro x
    have h:=hBound x
    simp only [encNat_apply,encBits_apply,polyBound] at h
    exact h.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨carriedNativeBitData F N,c+u,d+v,hH,
    carriedNativeBitData_two_heights F N c d u v hHeight hNHeight,?_,?_⟩ <;> intro x <;> rfl
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_pairWord {α : Type} {encA : α ↪ Word} (f g : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) (hg : ComputableTidilyInPolyTime g encA encBits) :
    ComputableTidilyInPolyTime (fun x => pairWord (f x) (g x)) encA encBits :=
  (bitsAppend ((bitsFrame encBits).comp hf) hg).of_enc_eq (fun _ => rfl)

lemma native_extendedQueryDataWord {α : Type} {encA : α ↪ Word} (w : α → Word) (B Q P : α → ℕ)
    (hw : ComputableTidilyInPolyTime w encA encBits)
    (hB : ComputableTidilyInPolyTime B encA encNat) (hQ : ComputableTidilyInPolyTime Q encA encNat)
    (hP : ComputableTidilyInPolyTime P encA encNat) :
    ComputableTidilyInPolyTime (fun x => extendedQueryDataWord (w x) (B x) (Q x) (P x)) encA encBits := by
  exact (native_pairWord _ _ hw (native_pairWord _ _ (natBits.comp hB)
    (native_pairWord _ _ (natBits.comp hQ) (natBits.comp hP)))).of_enc_eq (fun _ => rfl)

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
def formulaNodeDecoder : Decoder (encPair encBits (encList encNat)) := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
def formulaNodeDecode (z : Word) : Word × List ℕ := formulaNodeDecoder.decode z

def formulaNodeChild (q : Word × ℕ) : Word :=
  let p := formulaNodeDecode q.1
  formulaNodeCode p.1 (p.2++[q.2])

lemma formulaNodeDecode_code (x : Word) (path : List ℕ) : formulaNodeDecode (formulaNodeCode x path)=(x,path) :=
  formulaNodeDecoder.decode_enc (x,path)
lemma formulaNodeChild_code (x : Word) (path : List ℕ) (i : ℕ) :
    formulaNodeChild (formulaNodeCode x path,i)=formulaNodeCode x (path++[i]) := by
  simp only [formulaNodeChild,formulaNodeDecode_code]
lemma native_formulaNodeDecode :
    ComputableTidilyInPolyTime formulaNodeDecode encBits (encPair encBits (encList encNat)) :=
  formulaNodeDecoder.computableInPolyTime.tidy
lemma native_formulaNodeCode :
    ComputableTidilyInPolyTime (fun p : Word × List ℕ => formulaNodeCode p.1 p.2)
      (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
lemma native_formulaNodeChild :
    ComputableTidilyInPolyTime formulaNodeChild (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hp := native_formulaNodeDecode.comp hi.fst'
  have hs := cons' hi.snd' (const ([] : List ℕ))
  have hpath := listAppend' hp.snd' hs
  exact native_formulaNodeCode.comp (hp.fst'.prod hpath)
lemma formulaNodeDecode_root_length (z : Word) : (formulaNodeDecode z).1.length ≤ z.length := by
  change (unframe z).length ≤ z.length
  have hh := length_unframe_add_dropFrame_le z
  omega
lemma formulaNodeCode_root_length (x : Word) : (formulaNodeCode x []).length=2*x.length+1 := by
  change (frame x++[]).length=_
  simp only [List.append_nil,length_frame]
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
lemma explicit_rational_nat_difference (a b D : ℕ) :
    (explicitRationalPair (decide (b < a),((b-a)+(a-b),D))).value=
      ((b : ℚ)-a)/(D : ℚ) := by
  by_cases h : b < a
  · have hZero : b-a=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
    have hCast : ((a-b : ℕ) : ℚ)=(a : ℚ)-b:=Nat.cast_sub (Nat.le_of_lt h)
    simp only [explicitRationalPair,RationalPair.value,h,decide_true,ite_true,hZero,zero_add,
      Int.cast_neg,Int.cast_natCast,hCast]
    congr 1
    ring
  · have hLe : a ≤ b:=by omega
    have hZero : a-b=0:=Nat.sub_eq_zero_of_le hLe
    have hCast : ((b-a : ℕ) : ℚ)=(b : ℚ)-a:=Nat.cast_sub hLe
    simp only [explicitRationalPair,RationalPair.value,h,decide_false,ite_false,hZero,add_zero,
      Bool.false_eq_true,Int.cast_natCast,hCast]
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma matrix_row_determinant_expansion {R : Type} [CommRing R] {n : ℕ}
    (M V : Matrix (Fin n) (Fin n) R) :
    (M*V).det=∑ a : Fin n → Fin n,
      (∏ i : Fin n,M i (a i))*(Matrix.of (fun i j : Fin n=>V (a i) j)).det := by
  classical
  have hRows : M*V=Matrix.of (fun i : Fin n=>∑ j : Fin n,M i j • V j) := by
    apply Matrix.ext
    intro i k
    simp [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hRows]
  change Matrix.detRowAlternating.toMultilinearMap (fun i : Fin n=>∑ j : Fin n,M i j • V j)=_
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MultilinearMap.map_smul_univ,smul_eq_mul]
  rfl
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
lemma determinant_vandermonde_expansion {K : Type} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    M.det=∑ a : Fin n → Fin n,
      ((∏ i : Fin n,∏ j ∈ Finset.Ioi i,(((a j).val : K)-(a i).val))/
        (∏ i : Fin n,∏ j ∈ Finset.Ioi i,((j.val : K)-i.val)))*
          ∏ i : Fin n,M i (a i) := by
  classical
  let v : Fin n → K:=fun i=>(i.val : K)
  let V:=Matrix.vandermonde v
  have hV : V.det≠0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply Fin.ext
    exact Nat.cast_injective hij
  have hRows : M.det*V.det=∑ a : Fin n → Fin n,
      (∏ i : Fin n,M i (a i))*(Matrix.vandermonde (fun i=>v (a i))).det := by
    rw [←Matrix.det_mul,matrix_row_determinant_expansion]
    rfl
  calc
    M.det=(M.det*V.det)/V.det := (mul_div_cancel_right₀ _ hV).symm
    _ = (∑ a : Fin n → Fin n,
        (∏ i : Fin n,M i (a i))*(Matrix.vandermonde (fun i=>v (a i))).det)/V.det := by rw [hRows]
    _ = ∑ a : Fin n → Fin n,
        (Matrix.vandermonde (fun i=>v (a i))).det/V.det*(∏ i : Fin n,M i (a i)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by simp only [V,v,Matrix.det_vandermonde]
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
lemma determinant_pair_product_expansion {K : Type} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    M.det=∑ a : Fin n → Fin n,
      (∏ i : Fin n,∏ j : Fin n,
        if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1)*
        ∏ i : Fin n,M i (a i) := by
  classical
  rw [determinant_vandermonde_expansion]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  have hRow : ∀ i : Fin n,
      (∏ j : Fin n,if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1)=
      ∏ j ∈ Finset.Ioi i,(((a j).val : K)-(a i).val)/((j.val : K)-i.val) := by
    intro i
    rw [←Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [hRow,Finset.prod_div_distrib]
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def determinantArithmeticLeaf {K : Type} [Field K] (n : ℕ)
    (M : ℕ → ℕ → K) (t q : ℕ) : K :=
  if n=0 then 1
  else if q < n*n then
    let i:=q/n
    let j:=q%n
    if i < j then
      (((t/n^j%n : ℕ) : K)-(t/n^i%n : ℕ))/((j : K)-i)
    else 1
  else
    let i:=(q-n*n)%n
    M i (t/n^i%n)
lemma determinant_tuple_code_digit {n : ℕ} (a : Fin n → Fin n) (i : Fin n) :
    (finFunctionFinEquiv a).val/n^i.val%n=(a i).val := by
  have h:=congrArg (fun f : Fin n → Fin n=>(f i).val)
    ((finFunctionFinEquiv (m:=n) (n:=n)).symm_apply_apply a)
  exact h
lemma determinantArithmeticLeaf_pair {K : Type} [Field K] {n : ℕ} (hN : 0 < n)
    (M : ℕ → ℕ → K) (a : Fin n → Fin n) (i j : Fin n) :
    determinantArithmeticLeaf n M (finFunctionFinEquiv a).val (j.val+n*i.val)=
      if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1 := by
  have hQ : j.val+n*i.val < n*n := by
    have hI:=i.isLt
    have hJ:=j.isLt
    nlinarith
  have hDiv : (j.val+n*i.val)/n=i.val := by
    rw [Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt j.isLt,zero_add]
  have hMod : (j.val+n*i.val)%n=j.val := by simp [Nat.mod_eq_of_lt j.isLt]
  simp only [determinantArithmeticLeaf,ne_of_gt hN,if_false,if_pos hQ,hDiv,hMod]
  rw [determinant_tuple_code_digit a j,determinant_tuple_code_digit a i]
  rfl
lemma determinantArithmeticLeaf_entry {K : Type} [Field K] {n : ℕ} (hN : 0 < n)
    (M : ℕ → ℕ → K) (a : Fin n → Fin n) (i : Fin n) :
    determinantArithmeticLeaf n M (finFunctionFinEquiv a).val (n*n+i.val)=M i.val (a i).val := by
  have hQ : ¬n*n+i.val < n*n:=by omega
  simp only [determinantArithmeticLeaf,ne_of_gt hN,if_false,hQ,Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt i.isLt,determinant_tuple_code_digit a i]
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma determinant_input_value
    (n : Word → ℕ) (hN : ∀ x,n x ≤ x.length) (rho : Word → RationalPair)
    (entry : Word × (ℕ × ℕ) → Word) (x : Word) (t q : ℕ) :
    (augmentedRationalInputs rho (determinantInputChoose n) (determinantEntrySource n entry)
      (determinantInputConstant n) x (frame t.bits++q.bits)).value=
    determinantArithmeticLeaf (n x)
      (fun a b=>(rho (entry (x,(a,b)))).value) t q := by
  have hT : ofBits (unframe (frame t.bits++q.bits))=t := by
    simp only [unframe_frame_append,ofBits,Nat.foldr_bit_bits]
  have hQ : ofBits (dropFrame (frame t.bits++q.bits))=q := by
    simp only [dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  by_cases hZero : n x=0
  · simp [augmentedRationalInputs,determinantInputChoose,determinantInputConstant,
      determinantArithmeticLeaf,hZero,explicitRationalPair,RationalPair.value]
  have hPos : 0 < n x:=Nat.pos_of_ne_zero hZero
  by_cases hPair : q < n x*n x
  · have hi : q/n x < n x:=(Nat.div_lt_iff_lt_mul hPos).mpr hPair
    have hj : q%n x < n x:=Nat.mod_lt _ hPos
    have hDi:=determinantTupleDigit_correct n x t (q/n x) ((Nat.le_of_lt hi).trans (hN x))
    have hDj:=determinantTupleDigit_correct n x t (q%n x) ((Nat.le_of_lt hj).trans (hN x))
    by_cases hIJ : q/n x < q%n x
    · simp only [augmentedRationalInputs,determinantInputChoose,determinantInputConstant,
        determinantArithmeticLeaf,hZero,if_false,hT,hQ,hPair,decide_true,ite_true,hIJ]
      rw [explicit_rational_nat_difference,hDi,hDj,Nat.cast_sub (Nat.le_of_lt hIJ)]
    · simp only [augmentedRationalInputs,determinantInputChoose,determinantInputConstant,
        determinantArithmeticLeaf,hZero,if_false,hT,hQ,hPair,decide_true,ite_true,hIJ]
      simp [explicitRationalPair,RationalPair.value]
  · have hi : (q-n x*n x)%n x < n x:=Nat.mod_lt _ hPos
    have hDi:=determinantTupleDigit_correct n x t ((q-n x*n x)%n x) ((Nat.le_of_lt hi).trans (hN x))
    simp only [augmentedRationalInputs,determinantInputChoose,determinantEntrySource,
      determinantArithmeticLeaf,hZero,if_false,hT,hQ,hPair,decide_false,Bool.false_eq_true,hDi]
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueFractionAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionAdd residueJetAdd residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionSub residueJetSub residueJetMul modAdd modMul modSub encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionMul residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionDiv : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionDiv q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionDiv residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_41

section Component_42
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
end Component_42

section Component_43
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
end Component_43

section Component_44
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
end Component_44

section Component_45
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
end Component_45

section Component_46
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def indexedFrameWord (p : Word × ℕ) : Word:=frame p.1++p.2.bits
lemma native_indexedFrameWord :
    ComputableTidilyInPolyTime indexedFrameWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
    (natBits.comp (snd encBits encNat))
def determinantLeafAddress (z : Word) : Word:=frame (dropFrame (unframe z))++dropFrame z
lemma native_determinantLeafAddress :
    ComputableTidilyInPolyTime determinantLeafAddress encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp
    (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe))
      ComputableTidilyInPolyTime.dropFrame
def determinantTermArity (n : Word → ℕ) (y : Word) : ℕ:=
  n (unframe y)*n (unframe y)+n (unframe y)
lemma native_determinantTermArity (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantTermArity n) encBits encNat := by
  have hN:=hn.comp ComputableTidilyInPolyTime.unframe
  exact binary_add' (binary_mul' hN hN) hN
noncomputable def determinantTermFormula (n : Word → ℕ) (y : Word) : ConstantFreeRationalFormula Word :=
  .prod (determinantTermArity n y)
    (fun q=>.input (determinantLeafAddress (indexedFrameWord (y,q.val))))
noncomputable def determinantUniformFormula (n : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word :=
  .sum (determinantTupleCount n x)
    (fun t=>determinantTermFormula n (indexedFrameWord (x,t.val)))
lemma determinant_uniform_formula (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    UniformRationalFormulaFamily (determinantUniformFormula n) := by
  have hLeaf:=uniform_native_input_formula determinantLeafAddress native_determinantLeafAddress
  have hTerm:=uniform_rational_formula_prod (determinantTermArity n) indexedFrameWord
    (fun z=>.input (determinantLeafAddress z)) (native_determinantTermArity n hn) native_indexedFrameWord hLeaf
  exact uniform_rational_formula_sum (determinantTupleCount n) indexedFrameWord
    (determinantTermFormula n) (native_determinantTupleCount n hn) native_indexedFrameWord hTerm
lemma determinant_uniform_formula_depth (n : Word → ℕ) (x : Word) :
    (determinantUniformFormula n x).depth ≤ 2 := by
  simp [determinantUniformFormula,determinantTermFormula,ConstantFreeRationalFormula.depth]
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma determinant_indexed_expansion {K : Type} [Field K] [CharZero K] (n : ℕ)
    (M : ℕ → ℕ → K) :
    (Matrix.of (fun i j : Fin n=>M i.val j.val)).det=
      ∑ t : Fin (n^n),∏ q : Fin (n*n+n),determinantArithmeticLeaf n M t.val q.val := by
  classical
  cases n with
  | zero=>simp [determinantArithmeticLeaf]
  | succ n=>
    let N:=n+1
    rw [determinant_pair_product_expansion]
    apply Fintype.sum_equiv (finFunctionFinEquiv (m:=N) (n:=N))
    intro a
    rw [Fin.prod_univ_add (fun q : Fin (N*N+N)=>determinantArithmeticLeaf N M (finFunctionFinEquiv a).val q.val)]
    have hPairs :
        (∏ q : Fin (N*N),determinantArithmeticLeaf N M (finFunctionFinEquiv a).val q.val)=
        ∏ i : Fin N,∏ j : Fin N,
          if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1 := by
      rw [←(finProdFinEquiv (m:=N) (n:=N)).prod_comp
        (fun q : Fin (N*N)=>determinantArithmeticLeaf N M (finFunctionFinEquiv a).val q.val)]
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro j hj
      exact determinantArithmeticLeaf_pair (by omega : 0 < N) M a i j
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    rw [hPairs]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    symm
    exact determinantArithmeticLeaf_entry (by omega : 0 < N) M a i
end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
lemma determinant_leaf_address_code (x : Word) (t q : ℕ) :
    determinantLeafAddress (indexedFrameWord (indexedFrameWord (x,t),q))=
      frame t.bits++q.bits := by
  simp [determinantLeafAddress,indexedFrameWord,unframe_frame_append,dropFrame_frame_append]
lemma determinant_uniform_formula_value
    (n : Word → ℕ) (hN : ∀ x,n x ≤ x.length)
    (M : Word → ℕ → ℕ → ℚ) (v : Word → Word → RationalPair)
    (hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=determinantArithmeticLeaf (n x) (M x) t q)
    (x : Word) :
    (determinantUniformFormula n x).eval (fun i=>(v x i).value)=
      (Matrix.of (fun i j : Fin (n x)=>M x i.val j.val)).det := by
  classical
  have hTerm : ∀ t : ℕ,
      (determinantTermFormula n (indexedFrameWord (x,t))).eval (fun i=>(v x i).value)=
      ∏ q : Fin (n x*n x+n x),(v x (frame t.bits++q.val.bits)).value := by
    intro t
    unfold determinantTermFormula
    have hArity : determinantTermArity n (indexedFrameWord (x,t))=n x*n x+n x := by
      simp only [determinantTermArity,indexedFrameWord,unframe_frame_append]
    rw [hArity]
    simp only [ConstantFreeRationalFormula.eval,determinantLeafAddress,
      indexedFrameWord,unframe_frame_append,dropFrame_frame_append]
  simp only [determinantUniformFormula,ConstantFreeRationalFormula.eval]
  rw [determinantTupleCount_correct n x (hN x)]
  simp_rw [hTerm,hSpec x]
  exact (determinant_indexed_expansion (n x) (M x)).symm
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma retained_determinant_evaluation
    (F n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits)
    (hN : ∀ x,n x ≤ x.length) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+8884) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 5 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (formulaNodeCode x [])=
        (Matrix.of (fun a b : Fin (n x)=>rationalNodeValue F (entry (x,(a.val,b.val))))).det := by
  obtain ⟨H,ch,dh,hHBits,hHHeight,hOld,hNew⟩:=
    adjoin_native_natural_data F (determinantConstantNaturalTable n) j c d hBits hHeight
      (native_determinantConstantNaturalTable n hn)
  let mag:=retainedDeterminantInputWord n entry 0
  let sign:=retainedDeterminantInputWord n entry 1
  let den:=retainedDeterminantInputWord n entry 2
  have hDen:=retained_determinant_input_positive F H n entry hOld hNew hPositive
  obtain ⟨G,C,E,hG,hGHeight,hGPositive,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle H (determinantUniformFormula n) mag sign den 2 (j+2) ch dh
      hHBits hHHeight hDen (native_retainedDeterminantInputWord n entry 0 hn hEntry)
      (native_retainedDeterminantInputWord n entry 1 hn hEntry)
      (native_retainedDeterminantInputWord n entry 2 hn hEntry)
      (determinant_uniform_formula n hn) (determinant_uniform_formula_depth n)
  let v:=augmentedRationalInputs (rationalNodeRepresentation F) (determinantInputChoose n)
    (determinantEntrySource n entry) (determinantInputConstant n)
  have hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=
      determinantArithmeticLeaf (n x)
        (fun a b=>(rationalNodeRepresentation F (entry (x,(a,b)))).value) t q:=
    determinant_input_value n hN (rationalNodeRepresentation F) entry
  refine ⟨G,C,E,?_,hGHeight,hGPositive,?_,?_⟩
  · have hLevel : (j+2)+4+4439*2=j+8884:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hCarry (true::x)).trans (hOld x)
  · intro x
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hv
    rw [hv]
    calc
      _ = (determinantUniformFormula n x).eval (fun i=>(v x i).value) := by
        apply congrArg ((determinantUniformFormula n x).eval)
        funext i
        exact retained_determinant_input_value F H n entry hOld hNew x i
      _ = _ := by
        simpa only [rationalNodeRepresentation_value] using
          determinant_uniform_formula_value n hN
            (fun x a b=>(rationalNodeRepresentation F (entry (x,(a,b)))).value) v hSpec x
end APSCounting893.Main
end Component_49

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits)
    (hN : ∀ x,n x ≤ x.length) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+8884) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 5 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        (Matrix.of (fun a b : Fin (n x)=>rationalNodeValue F (entry (x,(a.val,b.val))))).det := by
  exact retained_determinant_evaluation F n entry j c d hBits hHeight hPositive hn hEntry hN
