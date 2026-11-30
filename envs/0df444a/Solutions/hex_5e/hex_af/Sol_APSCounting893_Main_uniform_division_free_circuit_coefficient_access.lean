-- Prove2me | solution 1 for APSCounting893.Main.uniform_division_free_circuit_coefficient_access
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:06:16.256269+00:00
-- url     : https://prove2.me/submissions/7bdd28be-0037-408a-ae7b-74d031902978

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_34.hex_f1.Def_APSCounting893_Main_ModularJacobianData
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Size
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_96.hex_e2.Thm_APSCounting893_Main_coefficient_source_bits_in_ch
import Theorems.hex_5c.hex_1c.Thm_APSCounting893_Main_decoded_univariate_coefficient_representation
import Theorems.hex_87.hex_f7.Thm_APSCounting893_Main_kronecker_substitution_coefficient
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma naturalDigitStep_size (B acc v : ℕ) :
    (v+B*acc).bits.length ≤ acc.bits.length+B.bits.length+v.bits.length+1 := by
  have hA:=Nat.size_add_le v (B*acc)
  have hM:=Nat.size_mul_le B acc
  simp only [Nat.size_eq_bits_len]
  omega
lemma native_naturalOfDigits : ComputableTidilyInPolyTime
    (fun q : ℕ × List ℕ=>Nat.ofDigits q.1 q.2)
    (encPair encNat (encList encNat)) encNat := by
  let encI:=encPair encNat (encList encNat)
  have hlist:=(listReverse encNat).comp (snd encNat (encList encNat))
  have hi:=fst (encPair encI encNat) encNat
  have hv:=snd (encPair encI encNat) encNat
  have hstep:=binary_add' hv (binary_mul' hi.fst'.fst' hi.snd')
  have hfold : ComputableTidilyInPolyTime
      (fun q : ℕ × List ℕ=>q.2.reverse.foldl (fun acc v=>v+q.1*acc) 0) encI encNat := by
    apply foldlWithInput_of_bounded_growth
      (growth:=fun q : ℕ × List ℕ=>q.1.bits.length+(encList encNat q.2).length+1)
      (const 0) ⟨hlist,hstep,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 1 1 ?_,?_⟩
    · intro q
      simp only [encI,length_encPair,encNat_apply,pow_one,mul_one]
      omega
    · intro q acc v hv
      have hm:v ∈ q.2 := by simpa only [Function.comp_apply,List.mem_reverse] using hv
      have hb:=length_le_encList_of_mem encNat hm
      have hh:=naturalDigitStep_size q.1 acc v
      simp only [encNat_apply] at hb ⊢
      omega
  apply hfold.of_enc_eq
  intro q
  rw [Nat.ofDigits_eq_foldr,List.foldl_reverse]
  simp only [Nat.cast_id]
end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z < 0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num < 0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawVariable : ComputableTidilyInPolyTime rawVariable encNat encRawGate := by
  exact (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const false)))

lemma native_rawConstant : ComputableTidilyInPolyTime rawConstant
    (encPair (encPair encBool encNat) encNat) encRawGate := by
  have hi := id' (encIn:=encPair (encPair encBool encNat) encNat)
  exact (const 1).prod (hi.fst'.snd'.prod (hi.snd'.prod hi.fst'.fst'))

lemma native_rawOperation : ComputableTidilyInPolyTime
    (fun p : ℕ × (ℕ × ℕ) => rawOperation p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encRawGate := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const false)))

lemma native_decodeRawConstantBody : ComputableTidilyInPolyTime decodeRawConstantBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hz := (optionSome (encPair encRawGate encBits)).comp
    ((const (rawConstant ((false,0),1))).prod hw)
  have hr := (native_decoderMap _ _ rawConstant decodeRawRational
    native_decodeRawRational native_rawConstant).comp hw
  exact hzero.ite_decide hz (hone.ite_decide hr (const none))

lemma native_decodeRawConstant : ComputableTidilyInPolyTime decodeRawConstant encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawConstantBody

lemma native_decodeRawGateBody : ComputableTidilyInPolyTime decodeRawGateBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hsmall := binary_le' hn (const 5)
  have hv := (native_decoderMap encNat encRawGate rawVariable decodeNat
    native_decodeNat native_rawVariable).comp hw
  have hc := native_decodeRawConstant.comp hw
  have hop := native_decoderWith encNat (encPair encNat encNat) encRawGate
    (decoderPair decodeNat decodeNat) rawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_rawOperation
  exact hzero.ite_decide hv (hone.ite_decide hc (hsmall.ite_decide hop (const none)))

lemma native_decodeRawGate : ComputableTidilyInPolyTime decodeRawGate encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawGateBody

lemma native_decodeRawCircuit : ComputableTidilyInPolyTime decodeRawCircuit encBits
    (encOption (encPair encRawCircuit encBits)) :=
  native_decoderPair encNat (encPair (encList encRawGate) (encList encNat)) decodeNat _
    native_decodeNat
    (native_decoderPair (encList encRawGate) (encList encNat) _ _
      (native_decoderList encRawGate decodeRawGate native_decodeRawGate)
      (native_decoderList encNat decodeNat native_decodeNat))

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma native_kroneckerPackingRadix : ComputableTidilyInPolyTime kroneckerPackingRadix encBits encNat := coefficient_source_bits_in_ch.2.1
lemma native_kroneckerPackingWidth : ComputableTidilyInPolyTime kroneckerPackingWidth encBits encNat := coefficient_source_bits_in_ch.2.2.1
lemma native_kroneckerPackingCount : ComputableTidilyInPolyTime kroneckerPackingCount encBits encNat := coefficient_source_bits_in_ch.2.2.2.1
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def coefficientExponentVector (w : Word) : List ℕ :=
  ((decoderList decodeNat (dropFrame w)).getD ([],[])).1
lemma native_coefficientExponentVector : ComputableTidilyInPolyTime coefficientExponentVector encBits (encList encNat) := by
  have hp:=(native_decoderList encNat decodeNat native_decodeNat).comp ComputableTidilyInPolyTime.dropFrame
  have hg:=optionGetDWithInput hp (const ([],[]))
  exact hg.fst'
def coefficientQueryIndex (w : Word) : ℕ :=
  let a:=unframe w
  let ds:=coefficientExponentVector w
  let B:=kroneckerPackingRadix a
  if ds.length ≤ a.length then
    if ds.all (fun v=>decide (v < B)) then Nat.ofDigits B ds else kroneckerPackingCount a
  else kroneckerPackingCount a
lemma native_coefficientQueryIndex : ComputableTidilyInPolyTime coefficientQueryIndex encBits encNat := by
  have hA:=ComputableTidilyInPolyTime.unframe
  have hB:=native_kroneckerPackingRadix.comp hA
  have hN:=native_kroneckerPackingCount.comp hA
  have hValue:=native_naturalOfDigits.comp (hB.prod native_coefficientExponentVector)
  have hz:=fst encBits encNat
  have hv:=snd encBits encNat
  have hTest:=binary_lt' hv (hB.comp hz)
  have hAll:=allWithInput (test:=fun (w : Word) (v : ℕ)=>decide (v < kroneckerPackingRadix (unframe w)))
    native_coefficientExponentVector hTest
  have hDsLen:=unary_to_binary.comp ((ComputableTidilyInPolyTime.length encNat).comp native_coefficientExponentVector)
  have hALen:=unary_to_binary.comp (length_bits.comp hA)
  exact (ite_decide (binary_le' hDsLen hALen) (hAll.cond hValue hN) hN).of_enc_eq (fun _=>rfl)
def coefficientQueryTransform (w : Word) : Word :=
  frame (unframe w)++(coefficientQueryIndex w).bits
lemma native_coefficientQueryTransform : ComputableTidilyInPolyTime coefficientQueryTransform encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp ComputableTidilyInPolyTime.unframe)
    (natBits.comp native_coefficientQueryIndex)
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_18

section Component_19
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
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
lemma ofDigits_ofFn_kronecker (B : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    Nat.ofDigits B (List.ofFn e)=kroneckerExponent B e := by
  induction n with
  | zero=>simp [kroneckerExponent]
  | succ n ih=>
    rw [List.ofFn_succ,Nat.ofDigits_cons,kroneckerExponent_succ,ih]
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
lemma kroneckerExponent_castLE {n L : ℕ} (hn : n ≤ L) (B : ℕ) (e : Fin n →₀ ℕ) :
    kroneckerExponent B (e.mapDomain (Fin.castLE hn))=kroneckerExponent B e := by
  classical
  unfold kroneckerExponent
  rw [←Finsupp.sum_fintype (e.mapDomain (Fin.castLE hn)) (fun i a=>a*B^i.val) (fun _=>by simp),
    ←Finsupp.sum_fintype e (fun i a=>a*B^i.val) (fun _=>by simp)]
  rw [Finsupp.sum_mapDomain_index_inj (Fin.castLE_injective hn)]
  rfl
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decodeRawConstant_empty (rest : Word) :
    decodeRawConstant (encodeList encodeRat [] ++ rest) =
      some (rawConstant ((false,0),1),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,decodeNat_code,decodeRawConstantBody]

lemma decodeRawConstant_singleton (q : ℚ) (rest : Word) :
    decodeRawConstant (encodeList encodeRat [q] ++ rest) =
      some (rawConstant ((decide (q.num < 0),q.num.natAbs),q.den),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,List.append_assoc,decodeNat_code,
    decodeRawConstantBody,decoderMap,decodeRawRational_encodeRat]

lemma decodeRawGate_code {n : ℕ} (g : ArithmeticGate n)
    (hvalid : match g with | .constant cs => cs.length ≤ 1 | _ => True)
    (rest : Word) :
    decodeRawGate (g.encode ++ rest) = some (g.raw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderMap]
  | constant cs =>
    have hc : cs=[] ∨ ∃ q, cs=[q] := by
      cases cs with
      | nil => exact Or.inl rfl
      | cons q cs =>
        cases cs with
        | nil => exact Or.inr ⟨q,rfl⟩
        | cons q' cs => simp at hvalid
    rcases hc with rfl | ⟨q,rfl⟩
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_empty]
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_singleton]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderWith,decoderPair]

lemma arithmeticGate_encode_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  have h (k : ℕ) : 0 < (encodeNat k).length := by
    simp [encodeNat]
  cases g <;> simp only [ArithmeticGate.encode,List.length_append] <;> have := h 0 <;>
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

lemma decodeRawCircuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (rest : Word) :
    decodeRawCircuit (C.encode ++ rest) = some (C.raw,rest) := by
  have hgate : ∀ g ∈ C.gates, ∀ rest, decodeRawGate (g.encode++rest)=some (g.raw,rest) := by
    intro g hg rest
    apply decodeRawGate_code
    have hh := hvalid.1 g hg
    cases g with
    | constant cs => exact hh.1
    | «variable» i | add a b | sub a b | mul a b | div a b => trivial
  have hgs : ∀ rest, decoderList decodeRawGate (encodeList ArithmeticGate.encode C.gates++rest)=
      some (C.gates.map ArithmeticGate.raw,rest) := by
    intro rest
    exact decoderList_mapped_code decodeRawGate ArithmeticGate.encode ArithmeticGate.raw C.gates
      hgate (fun g _ => arithmeticGate_encode_pos g) rest
  have hos : ∀ rest, decoderList decodeNat (encodeList encodeNat C.outputs++rest)=
      some (C.outputs,rest) := by
    intro rest
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ rest => decodeNat_code a rest)
      (fun a _ => by simp [encodeNat]) rest
  unfold decodeRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.raw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates ++ encodeList encodeNat C.outputs ++ rest) rest n (C.gates.map ArithmeticGate.raw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.raw) C.outputs
    · simpa [List.append_assoc] using hgs (encodeList encodeNat C.outputs++rest)
    · exact hos rest

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma decodedPolynomialSource_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (wire : ℕ) :
    decodedPolynomialSource (C.encode++wire.bits)=(C.raw,wire.bits) := by
  unfold decodedPolynomialSource
  rw [decodeRawCircuit_code C hvalid wire.bits]
  rfl
lemma decodedPolynomialGates_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (wire : ℕ) :
    decodedPolynomialGates (C.encode++wire.bits)=C.gates.map ArithmeticGate.raw := by
  unfold decodedPolynomialGates
  rw [decodedPolynomialSource_typed C hvalid wire]
  rfl
lemma decodedPolynomialWire_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (wire : ℕ) :
    decodedPolynomialWire (C.encode++wire.bits)=wire := by
  unfold decodedPolynomialWire
  rw [decodedPolynomialSource_typed C hvalid wire]
  simp only [ofBits,Nat.foldr_bit_bits]
end APSCounting893.Main
end Component_24

section Component_25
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
end Component_25

section Component_26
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
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawPointEntry : ComputableTidilyInPolyTime
    (fun q : RawAssignment × ℕ => rawPointEntry q.1 q.2)
    (encPair encRawAssignment encNat) (encPair encBool encNat) := by
  let encE := encPair encNat (encPair encBool encNat)
  have hi := id' (encIn:=encPair encRawAssignment encNat)
  have hs := fst (encPair encRawAssignment encNat) encE
  have he := snd (encPair encRawAssignment encNat) encE
  have ht := decide_eq' he.fst' hs.snd'
  have hfind := findWithInput (test:=fun (q : RawAssignment × ℕ) (e : ℕ × (Bool × ℕ)) => decide (e.1=q.2)) (encA:=encE) hi.fst' ht
  have hget := optionGetDWithInput hfind (const (0,(false,0)))
  exact hget.snd'

lemma native_rawPointResidue : ComputableTidilyInPolyTime
    (fun q : ℕ × (RawAssignment × ℕ) => rawPointResidue q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encRawAssignment encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encRawAssignment encNat))
  exact native_modSigned.comp (hi.fst'.prod (native_rawPointEntry.comp hi.snd'))

lemma signedNatValue_of_int (z : ℤ) : signedNatValue (decide (z < 0),z.natAbs)=z := by
  cases z <;> simp [signedNatValue] <;> omega

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

/-- Raw malformed division tags are interpreted as multiplication; valid division-free gates retain their semantics. -/

lemma sanitizedRawGate_typed {n : ℕ} (g : ArithmeticGate n)
    (hDivFree : match g with | .div _ _=>False | _=>True) : sanitizedRawGate g.raw=g.raw := by
  cases g <;> try exact hDivFree.elim
  all_goals simp [sanitizedRawGate,ArithmeticGate.raw,rawVariable,rawConstant,rawOperation]

lemma rawPolynomialGateValue_typed {n : ℕ} (prior : List (IntegerPolynomialPair n))
    (g : ArithmeticGate n) (hDivFree : match g with | .div _ _=>False | _=>True) :
    rawPolynomialGateValue n prior g.raw=integerGateValue prior g := by
  cases g with
  | «variable» i=>
    change rawPolynomialGateValue n prior (0,(i.val,(0,false)))=some (MvPolynomial.X i,1)
    simp only [rawPolynomialGateValue,ite_true,dif_pos i.isLt]
  | constant cs=>
    simp only [ArithmeticGate.raw,rawConstant,rawPolynomialGateValue,show (1 : ℕ)≠0 by decide,
      ite_false,ite_true,integerGateValue]
    congr 2
    exact congrArg MvPolynomial.C (signedNatValue_of_int (cs.headD 0).num)
  | add a b | sub a b | mul a b=>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [ArithmeticGate.raw,rawOperation,rawPolynomialGateValue,integerGateValue,ha,hb]
  | div a b=>exact hDivFree.elim
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

abbrev NumericFraction (R : Type) := R × R

def numericFractionMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (p : NumericFraction R) : NumericFraction S := (h p.1,h p.2)

def numericFractionGate {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (prior : List (NumericFraction R)) : ArithmeticGate n → Option (NumericFraction R)
  | .variable i => some (x i,1)
  | .constant cs => let q:=cs.headD 0;some ((q.num : R),(q.den : R))
  | .add a b => do
      let p←prior[a]?;let q←prior[b]?;return (p.1*q.2+q.1*p.2,p.2*q.2)
  | .sub a b => do
      let p←prior[a]?;let q←prior[b]?;return (p.1*q.2-q.1*p.2,p.2*q.2)
  | .mul a b => do
      let p←prior[a]?;let q←prior[b]?;return (p.1*q.1,p.2*q.2)
  | .div a b => do
      let p←prior[a]?;let q←prior[b]?;return (p.1*q.2,p.2*q.1)

def numericCircuitValues {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (C : ArithmeticCircuit n) : Option (List (NumericFraction R)) :=
  C.gates.foldl (fun acc g=>do
    let prior←acc
    let value←numericFractionGate x prior g
    return prior++[value]) (some [])

lemma numericFractionGate_integer_map {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (prior : List (IntegerPolynomialPair n)) (g : ArithmeticGate n) :
    numericFractionGate x (prior.map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x))) g=
      (integerGateValue prior g).map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x)) := by
  cases g with
  | «variable» i => simp [numericFractionGate,integerGateValue,numericFractionMap]
  | constant cs => simp [numericFractionGate,integerGateValue,numericFractionMap]
  | add a b | sub a b | mul a b | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [numericFractionGate,integerGateValue,ha,hb,List.getElem?_map,
        numericFractionMap,IntegerPolynomialPair.add,IntegerPolynomialPair.sub,IntegerPolynomialPair.mul,IntegerPolynomialPair.div]

lemma numericCircuitValues_integer_map {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (C : ArithmeticCircuit n) :
    numericCircuitValues x C=(integerCircuitValues C).map
      (List.map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x))) := by
  let f:=numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x)
  have hh (gs : List (ArithmeticGate n)) (acc : Option (List (IntegerPolynomialPair n))) :
      gs.foldl (fun acc g=>do
        let prior←acc
        let value←numericFractionGate x prior g
        return prior++[value]) (acc.map (List.map f))=
      (gs.foldl (fun acc g=>do
        let prior←acc
        let value←integerGateValue prior g
        return prior++[value]) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons]
      have heq : (do
          let prior←acc.map (List.map f)
          let value←numericFractionGate x prior g
          pure (prior++[value]))=
          (do
            let prior←acc
            let value←integerGateValue prior g
            pure (prior++[value])).map (List.map f) := by
        cases acc with
        | none => rfl
        | some prior =>
          change (numericFractionGate x (prior.map f) g).bind (fun value=>some (prior.map f++[value]))=
            ((integerGateValue prior g).bind (fun value=>some (prior++[value]))).map (List.map f)
          dsimp only [f]
          rw [numericFractionGate_integer_map]
          cases integerGateValue prior g <;> simp [List.map_append,f]
      rw [heq,ih]
  exact hh C.gates (some [])

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def rawNumericFractionGate {R : Type} [CommRing R] (L : ℕ) (x : Fin L → R)
    (prior : List (NumericFraction R)) (g : RawGate) : Option (NumericFraction R) :=
  if g.1=0 then some (if h : g.2.1 < L then (x ⟨g.2.1,h⟩,1) else (0,1))
  else if g.1=1 then some ((signedNatValue (g.2.2.2,g.2.1) : R),(g.2.2.1 : R))
  else do
    let a←prior[g.2.1]?
    let b←prior[g.2.2.1]?
    return if g.1=2 then (a.1*b.2+b.1*a.2,a.2*b.2)
      else if g.1=3 then (a.1*b.2-b.1*a.2,a.2*b.2) else (a.1*b.1,a.2*b.2)
lemma rawNumericFractionGate_integer_map {R : Type} [CommRing R] (L : ℕ) (x : Fin L → R)
    (prior : List (IntegerPolynomialPair L)) (g : RawGate) :
    rawNumericFractionGate L x
      (prior.map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x))) g=
      (rawPolynomialGateValue L prior g).map
        (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x)) := by
  by_cases h0 : g.1=0
  · by_cases hv : g.2.1 < L <;>
      simp [rawNumericFractionGate,rawPolynomialGateValue,h0,hv,numericFractionMap]
  by_cases h1 : g.1=1
  · simp [rawNumericFractionGate,rawPolynomialGateValue,h0,h1,numericFractionMap]
  by_cases h2 : g.1=2 <;> by_cases h3 : g.1=3 <;>
    cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;>
    simp [rawNumericFractionGate,rawPolynomialGateValue,h0,h1,h2,h3,ha,hb,List.getElem?_map,
      numericFractionMap,IntegerPolynomialPair.add,IntegerPolynomialPair.sub,IntegerPolynomialPair.mul]
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def renameIntegerPair {n L : ℕ} (f : Fin n → Fin L) (p : IntegerPolynomialPair n) :
    IntegerPolynomialPair L := (MvPolynomial.rename f p.1,MvPolynomial.rename f p.2)
lemma rawPolynomialGateValue_rename_typed {n L : ℕ} (hn : n ≤ L)
    (prior : List (IntegerPolynomialPair n)) (g : ArithmeticGate n)
    (hDivFree : match g with | .div _ _=>False | _=>True) :
    rawPolynomialGateValue L (prior.map (renameIntegerPair (Fin.castLE hn))) g.raw=
      (integerGateValue prior g).map (renameIntegerPair (Fin.castLE hn)) := by
  cases g with
  | «variable» i=>
    change rawPolynomialGateValue L (prior.map (renameIntegerPair (Fin.castLE hn)))
      (0,(i.val,(0,false)))=some (renameIntegerPair (Fin.castLE hn) (MvPolynomial.X i,1))
    have hi : i.val < L := i.isLt.trans_le hn
    simp [rawPolynomialGateValue,hi,renameIntegerPair]
    apply Fin.ext
    rfl
  | constant cs=>
    simp only [ArithmeticGate.raw,rawConstant,rawPolynomialGateValue,show (1 : ℕ)≠0 by decide,
      ite_false,ite_true,integerGateValue,Option.map_some]
    unfold renameIntegerPair
    simp only [MvPolynomial.rename_C]
    congr 2
    exact congrArg MvPolynomial.C (signedNatValue_of_int (cs.headD 0).num)
  | add a b | sub a b | mul a b=>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [ArithmeticGate.raw,rawOperation,rawPolynomialGateValue,integerGateValue,ha,hb,
        List.getElem?_map,renameIntegerPair,IntegerPolynomialPair.add,IntegerPolynomialPair.sub,
        IntegerPolynomialPair.mul,map_add,map_sub,map_mul]
  | div a b=>exact hDivFree.elim
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rawPolynomialCircuitValues_rename_typed {n L : ℕ} (hn : n ≤ L) (C : ArithmeticCircuit n)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True) :
    (integerCircuitValues C).map (List.map (renameIntegerPair (Fin.castLE hn)))=
      rawPolynomialCircuitValues L (C.gates.map ArithmeticGate.raw) := by
  let cast:=renameIntegerPair (Fin.castLE hn)
  let ts:=fun (acc : Option (List (IntegerPolynomialPair n))) (g : ArithmeticGate n)=>do
    let prior←acc
    let value←integerGateValue prior g
    return prior++[value]
  let rs:=fun (acc : Option (List (IntegerPolynomialPair L))) (g : RawGate)=>do
    let prior←acc
    let value←rawPolynomialGateValue L prior g
    return prior++[value]
  have hfold (gs : List (ArithmeticGate n))
      (hg : ∀ g ∈ gs,match g with | .div _ _=>False | _=>True)
      (acc : Option (List (IntegerPolynomialPair n))) :
      (gs.foldl ts acc).map (List.map cast)=
        (gs.map ArithmeticGate.raw).foldl rs (acc.map (List.map cast)) := by
    induction gs generalizing acc with
    | nil=>rfl
    | cons g gs ih=>
      simp only [List.foldl_cons,List.map_cons]
      rw [ih (fun a ha=>hg a (List.mem_cons_of_mem g ha))]
      congr 1
      cases acc with
      | none=>rfl
      | some prior=>
        change ((integerGateValue prior g).bind (fun p=>some (prior++[p]))).map
          (List.map cast)=
          (rawPolynomialGateValue L (prior.map cast) g.raw).bind
            (fun p=>some (prior.map cast++[p]))
        rw [rawPolynomialGateValue_rename_typed hn prior g (hg g (by simp))]
        cases integerGateValue prior g <;> simp [cast,List.map_append]
  exact hfold C.gates hDivFree (some [])
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueBinaryOperation : ComputableTidilyInPolyTime
    (fun q : (ℕ × ℕ) × (ResidueFraction × ResidueFraction) =>
      residueBinaryOperation q.1.1 q.1.2 q.2.1 q.2.2)
    (encPair (encPair encNat encNat) (encPair encResidueFraction encResidueFraction))
    encResidueFraction := by
  have hi := id' (encIn:=encPair (encPair encNat encNat) (encPair encResidueFraction encResidueFraction))
  have harg := hi.fst'.fst'.prod hi.snd'
  have ha := native_residueFractionAdd.comp harg
  have hs := native_residueFractionSub.comp harg
  have hm := native_residueFractionMul.comp harg
  have hd := native_residueFractionDiv.comp harg
  exact (decide_eq' hi.fst'.snd' (const 2)).ite_decide ha
    ((decide_eq' hi.fst'.snd' (const 3)).ite_decide hs
      ((decide_eq' hi.fst'.snd' (const 4)).ite_decide hm hd))

lemma native_residueGateBinary : ComputableTidilyInPolyTime
    (fun q : ℕ × (List ResidueFraction × RawGate) => residueGateBinary q.1 q.2.1 q.2.2)
    (encPair encNat (encPair (encList encResidueFraction) encRawGate))
    (encOption encResidueFraction) := by
  have hi := id' (encIn:=encPair encNat (encPair (encList encResidueFraction) encRawGate))
  have hl := native_getElem_binary encResidueFraction _ _ _ ((0,0),(1,0)) hi.snd'.fst' hi.snd'.snd'.snd'.fst'
  have hr := native_getElem_binary encResidueFraction _ _ _ ((0,0),(1,0)) hi.snd'.fst' hi.snd'.snd'.snd'.snd'.fst'
  have hld := optionGetDWithInput hl (const ((0,0),(1,0)))
  have hrd := optionGetDWithInput hr (const ((0,0),(1,0)))
  have hv := native_residueBinaryOperation.comp
    ((hi.fst'.prod hi.snd'.snd'.fst').prod (hld.prod hrd))
  have hsome := (optionSome encResidueFraction).comp hv
  have hguard := bool_and' hl.optionIsSome hr.optionIsSome
  exact hguard.cond hsome (const none)

lemma native_residueGateValue : ComputableTidilyInPolyTime
    (fun q : ResidueGateInput => residueGateValue q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
    encResidueGateInput (encOption encResidueFraction) := by
  have hi := id' (encIn:=encResidueGateInput)
  have hp := hi.fst'.fst'
  have ha := hi.fst'.snd'.fst'
  have hj := hi.fst'.snd'.snd'
  have hprior := hi.snd'.fst'
  have hg := hi.snd'.snd'
  have hpoint := native_rawPointResidue.comp (hp.prod (ha.prod hg.snd'.fst'))
  have hderiv := (decide_eq' hg.snd'.fst' hj).ite_decide
    (binary_mod' (const 1) hp) (const 0)
  have hone := binary_mod' (const 1) hp
  have hvar := (optionSome encResidueFraction).comp
    ((hpoint.prod hderiv).prod (hone.prod (const 0)))
  have hnum := native_modSigned.comp (hp.prod (hg.snd'.snd'.snd'.prod hg.snd'.fst'))
  have hden := binary_mod' hg.snd'.snd'.fst' hp
  have hconst := (optionSome encResidueFraction).comp
    ((hnum.prod (const 0)).prod (hden.prod (const 0)))
  have hbin := native_residueGateBinary.comp (hp.prod (hprior.prod hg))
  exact (decide_eq' hg.fst' (const 0)).ite_decide hvar
    ((decide_eq' hg.fst' (const 1)).ite_decide hconst hbin)

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma modAdd_cast (p a b : ℕ) : (modAdd p a b : ZMod p)=(a : ZMod p)+b := by
  simp [modAdd,ZMod.natCast_mod]

lemma modMul_cast (p a b : ℕ) : (modMul p a b : ZMod p)=(a : ZMod p)*b := by
  simp [modMul,ZMod.natCast_mod]

lemma modSub_cast (p a b : ℕ) (hp : 0 < p) :
    (modSub p a b : ZMod p)=(a : ZMod p)-b := by
  have hb : b%p ≤ a%p+p := by have := Nat.mod_lt b hp;omega
  simp [modSub,ZMod.natCast_mod,Nat.cast_sub hb]

lemma modSigned_cast (p : ℕ) (hp : 0 < p) (a : Bool × ℕ) :
    (modSigned p a : ZMod p) = if a.1 then -(a.2 : ZMod p) else (a.2 : ZMod p) := by
  cases a with
  | mk sign value => cases sign <;> simp [modSigned,modSub_cast, hp,ZMod.natCast_mod]

def residueJetCast (p : ℕ) (a : ResidueJet) : DualNumber (ZMod p) :=
  ((a.1 : ZMod p),(a.2 : ZMod p))

def residueFractionCast (p : ℕ) (a : ResidueFraction) :
    DualNumber (ZMod p) × DualNumber (ZMod p) :=
  (residueJetCast p a.1,residueJetCast p a.2)

lemma residueJetAdd_cast (p : ℕ) (a b : ResidueJet) :
    residueJetCast p (residueJetAdd p a b)=residueJetCast p a+residueJetCast p b := by
  apply TrivSqZeroExt.ext
  · change (modAdd p a.1 b.1 : ZMod p) = (a.1 : ZMod p) + b.1
    exact modAdd_cast p a.1 b.1
  · change (modAdd p a.2 b.2 : ZMod p) = (a.2 : ZMod p) + b.2
    exact modAdd_cast p a.2 b.2

lemma residueJetSub_cast (p : ℕ) (hp : 0 < p) (a b : ResidueJet) :
    residueJetCast p (residueJetSub p a b)=residueJetCast p a-residueJetCast p b := by
  apply TrivSqZeroExt.ext
  · change (modSub p a.1 b.1 : ZMod p) = (a.1 : ZMod p) - b.1
    exact modSub_cast p a.1 b.1 hp
  · change (modSub p a.2 b.2 : ZMod p) = (a.2 : ZMod p) - b.2
    exact modSub_cast p a.2 b.2 hp

lemma residueJetMul_cast (p : ℕ) (a b : ResidueJet) :
    residueJetCast p (residueJetMul p a b)=residueJetCast p a*residueJetCast p b := by
  apply TrivSqZeroExt.ext
  · change (modMul p a.1 b.1 : ZMod p) = (a.1 : ZMod p) * b.1
    exact modMul_cast p a.1 b.1
  · change (modAdd p (modMul p a.1 b.2) (modMul p a.2 b.1) : ZMod p) =
      (a.1 : ZMod p)*b.2+(a.2 : ZMod p)*b.1
    simp [modAdd_cast,modMul_cast]

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma residueFractionAdd_cast (p : ℕ) (a b : ResidueFraction) :
    residueFractionCast p (residueFractionAdd p a b)=
      ((residueFractionCast p a).1*(residueFractionCast p b).2+
        (residueFractionCast p b).1*(residueFractionCast p a).2,
        (residueFractionCast p a).2*(residueFractionCast p b).2) := by
  simp [residueFractionAdd,residueFractionCast,residueJetAdd_cast,residueJetMul_cast]

lemma residueFractionSub_cast (p : ℕ) (hp : 0 < p) (a b : ResidueFraction) :
    residueFractionCast p (residueFractionSub p a b)=
      ((residueFractionCast p a).1*(residueFractionCast p b).2-
        (residueFractionCast p b).1*(residueFractionCast p a).2,
        (residueFractionCast p a).2*(residueFractionCast p b).2) := by
  simp [residueFractionSub,residueFractionCast,residueJetSub_cast,residueJetMul_cast,hp]

lemma residueFractionMul_cast (p : ℕ) (a b : ResidueFraction) :
    residueFractionCast p (residueFractionMul p a b)=
      ((residueFractionCast p a).1*(residueFractionCast p b).1,
        (residueFractionCast p a).2*(residueFractionCast p b).2) := by
  simp [residueFractionMul,residueFractionCast,residueJetMul_cast]

lemma residueFractionDiv_cast (p : ℕ) (a b : ResidueFraction) :
    residueFractionCast p (residueFractionDiv p a b)=
      ((residueFractionCast p a).1*(residueFractionCast p b).2,
        (residueFractionCast p a).2*(residueFractionCast p b).1) := by
  simp [residueFractionDiv,residueFractionCast,residueJetMul_cast]

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

lemma rawPointEntry_correct {n : ℕ} (a : List (Fin n × ℤ)) (i : Fin n) :
    signedNatValue (rawPointEntry (rawAssignmentOf a) i.val) = sparseAssignmentPoint a i := by
  induction a with
  | nil => simp [rawPointEntry,rawAssignmentOf,sparseAssignmentPoint,signedNatValue]
  | cons e a ih =>
    rcases e with ⟨j,z⟩
    by_cases h : j=i
    · subst j
      simp [rawPointEntry,rawAssignmentOf,sparseAssignmentPoint,List.lookup_cons,signedNatValue_of_int]
    · have hbeq : (i == j) = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        exact h (beq_iff_eq.mp hh).symm
      have hv : j.val ≠ i.val := by intro hh;exact h (Fin.ext hh)
      simp only [rawAssignmentOf,List.map_cons,rawPointEntry,List.find?_cons,decide_eq_false hv,
        Bool.false_eq_true,if_false,Prod.snd,sparseAssignmentPoint,List.lookup_cons]
      simpa only [hbeq,Bool.false_eq_true,rawPointEntry,rawAssignmentOf,sparseAssignmentPoint] using ih
/- simpa [h,Ne.symm h,beq_iff_eq,rawPointEntry,rawAssignmentOf,sparseAssignmentPoint] using ih -/

lemma rawPointResidue_correct {n : ℕ} (p : ℕ) (hp : 0 < p)
    (a : List (Fin n × ℤ)) (i : Fin n) :
    (rawPointResidue p (rawAssignmentOf a) i.val : ZMod p) =
      (sparseAssignmentPoint a i : ZMod p) := by
  have hcast (entry : Bool × ℕ) : (modSigned p entry : ZMod p) =
      (signedNatValue entry : ZMod p) := by
    rw [modSigned_cast p hp]
    cases entry with
    | mk sign value => cases sign <;> simp [signedNatValue]
  rw [rawPointResidue,hcast,rawPointEntry_correct]

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma modSigned_int_cast (p : ℕ) (hp : 0 < p) (z : ℤ) :
    (modSigned p (decide (z < 0),z.natAbs) : ZMod p)=(z : ZMod p) := by
  rw [modSigned_cast p hp]
  have h := congrArg (fun t : ℤ => (t : ZMod p)) (signedNatValue_of_int z)
  simpa [signedNatValue] using h

@[simp] lemma residueJetCast_one (p : ℕ) : residueJetCast p (1%p,0)=1 := by
  apply TrivSqZeroExt.ext <;> simp [residueJetCast,ZMod.natCast_mod]

@[simp] lemma residueJetCast_zero (p : ℕ) : residueJetCast p (0,0)=0 := by
  apply TrivSqZeroExt.ext <;> simp [residueJetCast]

lemma residueGateValue_cast {n : ℕ} (p : ℕ) (hp : 0 < p) (a : List (Fin n × ℤ))
    (v : Fin n) (prior : List ResidueFraction) (g : ArithmeticGate n) :
    (residueGateValue p (rawAssignmentOf a) v.val prior g.raw).map (residueFractionCast p) =
      numericFractionGate (R:=DualNumber (ZMod p))
        (fun l => ((sparseAssignmentPoint a l : ZMod p),if l=v then 1 else 0))
        (prior.map (residueFractionCast p)) g := by
  cases g with
  | «variable» i =>
    simp only [ArithmeticGate.raw,rawVariable,residueGateValue,if_pos rfl,Option.map_some,
      numericFractionGate,residueFractionCast,residueJetCast_one,ite_true]
    congr 2
    apply TrivSqZeroExt.ext
    · exact rawPointResidue_correct p hp a i
    · by_cases h : i=v
      · subst i;simp [residueJetCast,ZMod.natCast_mod]
      · have hv : i.val ≠ v.val := by intro heq;exact h (Fin.ext heq)
        simp [residueJetCast,h,hv]
  | constant cs =>
    simp only [ArithmeticGate.raw,rawConstant,residueGateValue,show (1:ℕ)≠0 by decide,
      if_false,if_pos rfl,Option.map_some,numericFractionGate,residueFractionCast,ite_true]
    congr 2 <;> apply TrivSqZeroExt.ext <;>
      simp [residueJetCast,ZMod.natCast_mod]
    simpa using modSigned_int_cast p hp (cs.headD 0).num
  | add x y | sub x y | mul x y | div x y =>
    cases hx : prior[x]? <;> cases hy : prior[y]? <;>
      simp [ArithmeticGate.raw,rawOperation,residueGateValue,residueGateBinary,
        residueBinaryOperation,hx,hy,List.getElem?_map,numericFractionGate,
        residueFractionAdd_cast,residueFractionSub_cast,residueFractionMul_cast,
        residueFractionDiv_cast,hp]

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def residuePrimaryCast (p : ℕ) (a : ResidueFraction) : NumericFraction (ZMod p) :=
  ((a.1.1 : ZMod p),(a.2.1 : ZMod p))
lemma residuePrimaryCast_add (p : ℕ) (a b : ResidueFraction) :
    residuePrimaryCast p (residueFractionAdd p a b)=
    ((residuePrimaryCast p a).1*(residuePrimaryCast p b).2+
      (residuePrimaryCast p b).1*(residuePrimaryCast p a).2,
      (residuePrimaryCast p a).2*(residuePrimaryCast p b).2) := by
  simp [residuePrimaryCast,residueFractionAdd,residueJetAdd,residueJetMul,modAdd_cast,modMul_cast]
lemma residuePrimaryCast_sub (p : ℕ) (hp : 0 < p) (a b : ResidueFraction) :
    residuePrimaryCast p (residueFractionSub p a b)=
    ((residuePrimaryCast p a).1*(residuePrimaryCast p b).2-
      (residuePrimaryCast p b).1*(residuePrimaryCast p a).2,
      (residuePrimaryCast p a).2*(residuePrimaryCast p b).2) := by
  simp [residuePrimaryCast,residueFractionSub,residueJetSub,residueJetMul,modSub_cast,modMul_cast,hp]
lemma residuePrimaryCast_mul (p : ℕ) (a b : ResidueFraction) :
    residuePrimaryCast p (residueFractionMul p a b)=
    ((residuePrimaryCast p a).1*(residuePrimaryCast p b).1,
      (residuePrimaryCast p a).2*(residuePrimaryCast p b).2) := by
  simp [residuePrimaryCast,residueFractionMul,residueJetMul,modMul_cast]
lemma residueGateValue_raw_primary_cast (L p : ℕ) (hp : 0 < p)
    (a : RawAssignment) (x : Fin L → ZMod p) (j : ℕ)
    (hPoint : ∀ i : ℕ,(rawPointResidue p a i : ZMod p)=if h : i < L then x ⟨i,h⟩ else 0)
    (prior : List ResidueFraction) (g : RawGate) :
    (residueGateValue p a j prior (sanitizedRawGate g)).map (residuePrimaryCast p)=
      rawNumericFractionGate L x (prior.map (residuePrimaryCast p)) g := by
  by_cases h0 : g.1=0
  · have hsan : sanitizedRawGate g=g := if_pos (by omega)
    rw [hsan]
    by_cases hv : g.2.1 < L <;>
      simp [residueGateValue,rawNumericFractionGate,h0,hv,residuePrimaryCast,hPoint,ZMod.natCast_mod]
  by_cases h1 : g.1=1
  · have hsan : sanitizedRawGate g=g := if_pos (by omega)
    rw [hsan]
    simp [residueGateValue,rawNumericFractionGate,h0,h1,residuePrimaryCast,
      modSigned_cast,hp,signedNatValue,ZMod.natCast_mod]
  by_cases hsmall : g.1 ≤ 3
  · have htag : g.1=2 ∨ g.1=3 := by omega
    rcases htag with h2|h3
    · cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;>
        simp [sanitizedRawGate,hsmall,residueGateValue,residueGateBinary,residueBinaryOperation,
          rawNumericFractionGate,h0,h1,h2,ha,hb,List.getElem?_map,residuePrimaryCast_add]
    · cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;>
        simp [sanitizedRawGate,hsmall,residueGateValue,residueGateBinary,residueBinaryOperation,
          rawNumericFractionGate,h0,h1,h3,ha,hb,List.getElem?_map,residuePrimaryCast_sub,hp]
  · have h2 : g.1 ≠ 2 := by omega
    have h3 : g.1 ≠ 3 := by omega
    cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;>
      simp [sanitizedRawGate,hsmall,residueGateValue,residueGateBinary,residueBinaryOperation,
        rawNumericFractionGate,h0,h1,h2,h3,ha,hb,List.getElem?_map,residuePrimaryCast_mul]
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def rawNumericCircuitValues {R : Type} [CommRing R] (L : ℕ) (x : Fin L → R)
    (gates : List RawGate) : Option (List (NumericFraction R)) :=
  gates.foldl (fun acc g=>do
    let prior←acc
    let value←rawNumericFractionGate L x prior g
    return prior++[value]) (some [])
lemma rawNumericCircuitValues_integer_map {R : Type} [CommRing R] (L : ℕ)
    (x : Fin L → R) (gates : List RawGate) :
    (rawPolynomialCircuitValues L gates).map
      (List.map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x)))=
      rawNumericCircuitValues L x gates := by
  let cast := numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom R) x)
  let ps := fun (acc : Option (List (IntegerPolynomialPair L))) (g : RawGate)=>do
    let prior←acc
    let value←rawPolynomialGateValue L prior g
    return prior++[value]
  let ns := fun (acc : Option (List (NumericFraction R))) (g : RawGate)=>do
    let prior←acc
    let value←rawNumericFractionGate L x prior g
    return prior++[value]
  have hfold (gs : List RawGate) (acc : Option (List (IntegerPolynomialPair L))) :
      (gs.foldl ps acc).map (List.map cast)=gs.foldl ns (acc.map (List.map cast)) := by
    induction gs generalizing acc with
    | nil=>rfl
    | cons g gs ih=>
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      cases acc with
      | none=>rfl
      | some prior=>
        change ((rawPolynomialGateValue L prior g).bind (fun v=>some (prior++[v]))).map
          (List.map cast)=
          (rawNumericFractionGate L x (prior.map cast) g).bind (fun v=>some (prior.map cast++[v]))
        rw [rawNumericFractionGate_integer_map]
        cases rawPolynomialGateValue L prior g <;> simp [cast,List.map_append]
  exact hfold gates (some [])
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_safeModulus : ComputableTidilyInPolyTime safeModulus encNat encNat := by
  exact (binary_le' (const 2) (id' (encIn:=encNat))).ite_decide id' (const 2)

lemma native_residueCircuitStep : ComputableTidilyInPolyTime
    (fun q : (GateParameters × Option (List ResidueFraction)) × RawGate =>
      residueCircuitStep q.1.1 q.1.2 q.2)
    (encPair (encPair encGateParameters encResidueValues) encRawGate) encResidueValues := by
  let encI := encPair (encPair encGateParameters encResidueValues) encRawGate
  have hi := fst encI (encList encResidueFraction)
  have hprior := snd encI (encList encResidueFraction)
  have hpar := hi.fst'.fst'
  have hp := native_safeModulus.comp hpar.fst'
  have harg := (hp.prod hpar.snd').prod (hprior.prod hi.snd')
  have hgate := native_residueGateValue.comp harg
  have hsaved := fst (encPair encI (encList encResidueFraction)) encResidueFraction
  have hvalue := snd (encPair encI (encList encResidueFraction)) encResidueFraction
  have hlist := listAppend' (hprior.comp hsaved) (cons' hvalue (const []))
  have hsome := (optionSome (encList encResidueFraction)).comp hlist
  have hinner := optionElimWithInput
    (body:=fun (saved : ((GateParameters × Option (List ResidueFraction)) × RawGate) ×
      List ResidueFraction) (value : ResidueFraction) => some (saved.2++[value]))
    hgate (const (none : Option (List ResidueFraction))) hsome
  exact optionElimWithInput
    (body:=fun (q : (GateParameters × Option (List ResidueFraction)) × RawGate)
      (prior : List ResidueFraction) =>
        (residueGateValue (safeModulus q.1.1.1) q.1.1.2.1 q.1.1.2.2 prior q.2).elim none
          fun value => some (prior++[value]))
    ((fst (encPair encGateParameters encResidueValues) encRawGate).snd')
    (const (none : Option (List ResidueFraction))) hinner

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main
open Turing.MultiTapeTM

def ResidueJetBound (p : ℕ) (a : ResidueJet) : Prop := a.1 < p ∧ a.2 < p
def ResidueFractionBound (p : ℕ) (a : ResidueFraction) : Prop :=
  ResidueJetBound p a.1 ∧ ResidueJetBound p a.2

lemma residueJetAdd_bound (p : ℕ) (hp : 0 < p) (a b : ResidueJet) :
    ResidueJetBound p (residueJetAdd p a b) := by
  exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
lemma residueJetSub_bound (p : ℕ) (hp : 0 < p) (a b : ResidueJet) :
    ResidueJetBound p (residueJetSub p a b) := by
  exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
lemma residueJetMul_bound (p : ℕ) (hp : 0 < p) (a b : ResidueJet) :
    ResidueJetBound p (residueJetMul p a b) := by
  exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

lemma residueBinaryOperation_bound (p tag : ℕ) (hp : 0 < p) (a b : ResidueFraction) :
    ResidueFractionBound p (residueBinaryOperation p tag a b) := by
  unfold residueBinaryOperation
  split
  · exact ⟨residueJetAdd_bound p hp _ _,residueJetMul_bound p hp _ _⟩
  · split
    · exact ⟨residueJetSub_bound p hp _ _,residueJetMul_bound p hp _ _⟩
    · split <;> exact ⟨residueJetMul_bound p hp _ _,residueJetMul_bound p hp _ _⟩

lemma residueGateValue_bound (p : ℕ) (hp : 0 < p) (a : RawAssignment) (j : ℕ)
    (prior : List ResidueFraction) (g : RawGate) (value : ResidueFraction)
    (h : residueGateValue p a j prior g=some value) : ResidueFractionBound p value := by
  unfold residueGateValue at h
  split at h
  · cases h
    refine ⟨⟨?_,?_⟩,⟨Nat.mod_lt _ hp,hp⟩⟩
    · unfold rawPointResidue modSigned
      split <;> exact Nat.mod_lt _ hp
    · split <;> first | exact Nat.mod_lt _ hp | exact hp
  · split at h
    · cases h
      refine ⟨⟨?_,hp⟩,⟨Nat.mod_lt _ hp,hp⟩⟩
      unfold modSigned
      split <;> exact Nat.mod_lt _ hp
    · unfold residueGateBinary at h
      dsimp only at h
      split at h
      · cases h
        exact residueBinaryOperation_bound p _ hp _ _
      · contradiction

lemma residueFraction_encoding_bound (p : ℕ) (a : ResidueFraction)
    (ha : ResidueFractionBound p a) :
    (encResidueFraction a).length ≤ 9*p.bits.length+4 := by
  have hsize (v : ℕ) (hv : v < p) : v.bits.length ≤ p.bits.length := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.le_of_lt hv)
  have h1:=hsize _ ha.1.1
  have h2:=hsize _ ha.1.2
  have h3:=hsize _ ha.2.1
  have h4:=hsize _ ha.2.2
  simp only [encResidueFraction,encResidueJet,length_encPair,encNat_apply]
  omega

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma safeModulus_pos (p : ℕ) : 0 < safeModulus p := by unfold safeModulus;split <;> omega

lemma safeModulus_bits (p : ℕ) : (safeModulus p).bits.length ≤ p.bits.length+2 := by
  unfold safeModulus
  split
  · omega
  · change 2 ≤ p.bits.length+2
    omega

lemma residueCircuitStep_growth (par : GateParameters) (acc : Option (List ResidueFraction))
    (g : RawGate) :
    (encResidueValues (residueCircuitStep par acc g)).length ≤
      (encResidueValues acc).length+18*par.1.bits.length+45 := by
  cases acc with
  | none => simp [residueCircuitStep,encResidueValues]
  | some prior =>
    unfold residueCircuitStep
    simp only [Option.elim_some]
    cases hv : residueGateValue (safeModulus par.1) par.2.1 par.2.2 prior g with
    | none => simp [encResidueValues]
    | some value =>
      have hb := residueFraction_encoding_bound (safeModulus par.1) value
        (residueGateValue_bound _ (safeModulus_pos _) _ _ _ _ value hv)
      have hs := safeModulus_bits par.1
      simp only [encResidueValues,Option.elim_some,encOption_some,List.length_cons,
        encList_append,encList_cons,encList_nil,List.length_append,length_frame,List.length_nil]
      omega

lemma native_residueCircuitValues : ComputableTidilyInPolyTime
    (fun q : GateParameters × List RawGate => residueCircuitValues q.1 q.2)
    (encPair encGateParameters (encList encRawGate)) encResidueValues := by
  let encI := encPair encGateParameters (encList encRawGate)
  have hi := fst (encPair encI encResidueValues) encRawGate
  have hg := snd (encPair encI encResidueValues) encRawGate
  have hstep := native_residueCircuitStep.comp ((hi.fst'.fst'.prod hi.snd').prod hg)
  apply foldlWithInput_of_bounded_growth
    (growth:=fun q : GateParameters × List RawGate => 18*q.1.1.bits.length+45) (const (some ([] : List ResidueFraction)))
    ⟨snd encGateParameters (encList encRawGate),hstep,inferInstance,inferInstance⟩
  refine ⟨PolyBounded.of_forall_le 63 1 ?_,?_⟩
  · intro q
    have hleft := length_le_encPair_left encGateParameters (encList encRawGate) q
    have hp := length_le_encPair_left encNat (encPair encRawAssignment encNat) q.1
    simp only [encNat_apply] at hp
    change (encPair encNat (encPair encRawAssignment encNat) q.1).length ≤ _ at hleft
    simp only [pow_one]
    omega
  · intro q acc g _
    exact residueCircuitStep_growth q.1 acc g

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma residueCircuitValues_raw_primary_cast (L p : ℕ) (hp : 2 ≤ p)
    (a : RawAssignment) (x : Fin L → ZMod p) (j : ℕ)
    (hPoint : ∀ i : ℕ,(rawPointResidue p a i : ZMod p)=if h : i < L then x ⟨i,h⟩ else 0)
    (gates : List RawGate) :
    (residueCircuitValues (p,(a,j)) (gates.map sanitizedRawGate)).map
      (List.map (residuePrimaryCast p))=rawNumericCircuitValues L x gates := by
  let cast := residuePrimaryCast p
  have hg (prior : List ResidueFraction) (g : RawGate) :=
    residueGateValue_raw_primary_cast L p (by omega) a x j hPoint prior g
  have hh (gs : List RawGate) (acc : Option (List ResidueFraction)) :
      ((gs.map sanitizedRawGate).foldl (residueCircuitStep (p,(a,j))) acc).map
        (List.map cast)=
      gs.foldl (fun st g=>do
        let prior←st
        let value←rawNumericFractionGate L x prior g
        return prior++[value]) (acc.map (List.map cast)) := by
    induction gs generalizing acc with
    | nil=>rfl
    | cons g gs ih=>
      simp only [List.map_cons,List.foldl_cons]
      rw [ih]
      congr 1
      cases acc with
      | none=>rfl
      | some prior=>
        simp only [residueCircuitStep,Option.elim_some,safeModulus,if_pos hp]
        change ((residueGateValue p a j prior (sanitizedRawGate g)).elim none
          (fun value=>some (prior++[value]))).map (List.map cast)=
          (rawNumericFractionGate L x (prior.map cast) g).bind
            (fun value=>some (prior.map cast++[value]))
        have hgg : (residueGateValue p a j prior (sanitizedRawGate g)).map cast=
            rawNumericFractionGate L x (prior.map cast) g := hg prior g
        rw [←hgg]
        cases residueGateValue p a j prior (sanitizedRawGate g) <;> simp [cast,List.map_append]
  exact hh gates (some [])
lemma residueCircuitValues_raw_integer_cast (L p : ℕ) (hp : 2 ≤ p)
    (a : RawAssignment) (x : Fin L → ZMod p) (j : ℕ)
    (hPoint : ∀ i : ℕ,(rawPointResidue p a i : ZMod p)=if h : i < L then x ⟨i,h⟩ else 0)
    (gates : List RawGate) :
    (residueCircuitValues (p,(a,j)) (gates.map sanitizedRawGate)).map
      (List.map (residuePrimaryCast p))=
      (rawPolynomialCircuitValues L gates).map
        (List.map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) x))) := by
  rw [residueCircuitValues_raw_primary_cast L p hp a x j hPoint gates,
    rawNumericCircuitValues_integer_map]
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma residueCircuitOutput_raw_integer_cast (L p : ℕ) (hp : 2 ≤ p)
    (a : RawAssignment) (x : Fin L → ZMod p) (j : ℕ)
    (hPoint : ∀ i : ℕ,(rawPointResidue p a i : ZMod p)=if h : i < L then x ⟨i,h⟩ else 0)
    (gates : List RawGate) (wire : ℕ) :
    residuePrimaryCast p (residueCircuitOutput (p,(a,j)) (gates.map sanitizedRawGate) wire)=
      numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) x)
        (rawPolynomialCircuitOutput L gates wire) := by
  have hh:=residueCircuitValues_raw_integer_cast L p hp a x j hPoint gates
  unfold residueCircuitOutput rawPolynomialCircuitOutput
  cases hRes : residueCircuitValues (p,(a,j)) (gates.map sanitizedRawGate) <;>
    cases hPoly : rawPolynomialCircuitValues L gates
  · simp [residuePrimaryCast,numericFractionMap,safeModulus,if_pos hp,ZMod.natCast_mod]
  · simp only [hRes,hPoly,Option.map_none,Option.map_some] at hh
    contradiction
  · simp only [hRes,hPoly,Option.map_none,Option.map_some] at hh
    contradiction
  · rename_i rs ps
    simp only [hRes,hPoly,Option.map_some] at hh
    have he : rs.map (residuePrimaryCast p)=
        ps.map (numericFractionMap (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) x)) :=
      Option.some.inj hh
    have hw:=congrArg (fun ls=>ls[wire]?) he
    simp only [List.getElem?_map] at hw
    simp only [Option.getD_some]
    cases hr : rs[wire]? <;> cases hq : ps[wire]?
    · simp [residuePrimaryCast,numericFractionMap,safeModulus,if_pos hp,ZMod.natCast_mod]
    · simp [hr,hq] at hw
    · simp [hr,hq] at hw
    · simpa only [hr,hq,Option.map_some,Option.some.injEq,Option.getD_some] using hw
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rawPolynomialCircuitOutput_rename_typed {n L : ℕ} (hn : n ≤ L) (C : ArithmeticCircuit n)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (o : Fin C.outputs.length) :
    rawPolynomialCircuitOutput L (C.gates.map ArithmeticGate.raw) C.outputs[o]=
      renameIntegerPair (Fin.castLE hn) (integerCircuitOutput C o) := by
  unfold rawPolynomialCircuitOutput integerCircuitOutput
  rw [←rawPolynomialCircuitValues_rename_typed hn C hDivFree]
  cases hv : integerCircuitValues C with
  | none=>simp [renameIntegerPair]
  | some ps=>
    simp only [Option.map_some,Option.getD_some,List.getElem?_map]
    cases hp : ps[C.outputs[o]]? <;> simp [renameIntegerPair]
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decodedPolynomialOutput_rename_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (o : Fin C.outputs.length) (hn : n ≤ (C.encode++(C.outputs[o]).bits).length) :
    rawPolynomialCircuitOutput (C.encode++(C.outputs[o]).bits).length
      (decodedPolynomialGates (C.encode++(C.outputs[o]).bits))
      (decodedPolynomialWire (C.encode++(C.outputs[o]).bits))=
      renameIntegerPair (Fin.castLE hn) (integerCircuitOutput C o) := by
  rw [decodedPolynomialGates_typed C hvalid,decodedPolynomialWire_typed C hvalid]
  exact rawPolynomialCircuitOutput_rename_typed hn C hDivFree o
end APSCounting893.Main
end Component_47

section Component_48
namespace APSCounting893.Main
lemma kroneckerPolynomial_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i<B) (he : ∀ i,e i<B) :
    (kroneckerPolynomial B p).coeff (kroneckerExponent B e)=p.coeff e := kronecker_substitution_coefficient B hB p e hSupport he
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
local instance : CharZero CoefficientPresentation.rational.Field := inferInstanceAs (CharZero ℚ)

lemma integerPolynomialEmbedding_injective (n : ℕ) : Function.Injective (integerPolynomialEmbedding n) :=
  (IsFractionRing.injective (MvPolynomial (Fin n) CoefficientPresentation.rational.Field) _).comp
    (MvPolynomial.map_injective (Int.castRingHom CoefficientPresentation.rational.Field) Int.cast_injective)

lemma IntegerPolynomialPair.add_value {n : ℕ} (p q : IntegerPolynomialPair n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.add q).value=p.value+q.value := by
  have hp' : integerPolynomialEmbedding n p.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hp
  have hq' : integerPolynomialEmbedding n q.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hq
  simp only [add,value,map_add,map_mul]
  field_simp
  <;> ring

lemma IntegerPolynomialPair.sub_value {n : ℕ} (p q : IntegerPolynomialPair n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.sub q).value=p.value-q.value := by
  have hp' : integerPolynomialEmbedding n p.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hp
  have hq' : integerPolynomialEmbedding n q.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hq
  simp only [sub,value,map_sub,map_mul]
  field_simp
  <;> ring

lemma IntegerPolynomialPair.mul_value {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.mul q).value=p.value*q.value := by simp only [mul,value,map_mul,div_mul_div_comm]

lemma IntegerPolynomialPair.div_value {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.div q).value=p.value/q.value := by
  simp [div,value,map_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
namespace IntegerPolynomialPair
noncomputable def degree {n : ℕ} (p : IntegerPolynomialPair n) : ℕ := max p.1.totalDegree p.2.totalDegree

lemma degree_add {n : ℕ} (p q : IntegerPolynomialPair n) : (p.add q).degree ≤ p.degree+q.degree := by
  change max (p.1*q.2+q.1*p.2).totalDegree (p.2*q.2).totalDegree ≤ _
  apply max_le
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      change _ ≤ max p.1.totalDegree p.2.totalDegree+max q.1.totalDegree q.2.totalDegree
      omega
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

lemma degree_sub {n : ℕ} (p q : IntegerPolynomialPair n) : (p.sub q).degree ≤ p.degree+q.degree := by
  change max (p.1*q.2-q.1*p.2).totalDegree (p.2*q.2).totalDegree ≤ _
  apply max_le
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      change _ ≤ max p.1.totalDegree p.2.totalDegree+max q.1.totalDegree q.2.totalDegree
      omega
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

lemma degree_mul {n : ℕ} (p q : IntegerPolynomialPair n) : (p.mul q).degree ≤ p.degree+q.degree := by
  exact max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

lemma degree_div {n : ℕ} (p q : IntegerPolynomialPair n) : (p.div q).degree ≤ p.degree+q.degree := by
  exact max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _)))
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_left _ _)))
end IntegerPolynomialPair

lemma integerGateValue_degree_bound {n : ℕ} (prior : List (IntegerPolynomialPair n))
    (M : ℕ) (hM : 1 ≤ M) (hprior : ∀ p ∈ prior,p.degree ≤ M)
    (g : ArithmeticGate n) (p : IntegerPolynomialPair n) (hp : integerGateValue prior g=some p) : p.degree ≤ 2*M := by
  cases g with
  | «variable» i =>
    simp only [integerGateValue,Option.some.injEq] at hp
    subst p
    simp [IntegerPolynomialPair.degree]
    omega
  | «constant» cs =>
    simp only [integerGateValue,Option.some.injEq] at hp
    subst p
    simp only [IntegerPolynomialPair.degree,MvPolynomial.totalDegree_C,max_self]
    exact Nat.zero_le _
  | add a b | sub a b | mul a b | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;> simp [integerGateValue,ha,hb] at hp
    subst p
    rename_i p q
    have hp':=hprior p (List.mem_of_getElem? ha)
    have hq':=hprior q (List.mem_of_getElem? hb)
    first
    | exact (IntegerPolynomialPair.degree_add p q).trans (by omega)
    | exact (IntegerPolynomialPair.degree_sub p q).trans (by omega)
    | exact (IntegerPolynomialPair.degree_mul p q).trans (by omega)
    | exact (IntegerPolynomialPair.degree_div p q).trans (by omega)

end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rawPolynomialGateValue_degree_bound (L : ℕ) (prior : List (IntegerPolynomialPair L))
    (M : ℕ) (hM : 1 ≤ M) (g : RawGate)
    (hPrior : ∀ p ∈ prior,p.degree ≤ M)
    (p : IntegerPolynomialPair L) (hp : rawPolynomialGateValue L prior g=some p) :
    p.degree ≤ 2*M := by
  by_cases h0 : g.1=0
  · unfold rawPolynomialGateValue at hp
    rw [if_pos h0] at hp
    split_ifs at hp with hVar
    · have he:=Option.some.inj hp
      subst p
      simp [IntegerPolynomialPair.degree]
      omega
    · have he:=Option.some.inj hp
      subst p
      simp [IntegerPolynomialPair.degree]
  by_cases h1 : g.1=1
  · unfold rawPolynomialGateValue at hp
    rw [if_neg h0,if_pos h1] at hp
    have he:=Option.some.inj hp
    subst p
    simp only [IntegerPolynomialPair.degree,MvPolynomial.totalDegree_C,max_self]
    exact Nat.zero_le _
  unfold rawPolynomialGateValue at hp
  rw [if_neg h0,if_neg h1] at hp
  cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;>
    simp only [ha,hb,Option.bind_none,Option.bind_some] at hp
  all_goals try contradiction
  rename_i a b
  have hA:=hPrior a (List.mem_of_getElem? ha)
  have hB:=hPrior b (List.mem_of_getElem? hb)
  split_ifs at hp with h2 h3
  · have he:=Option.some.inj hp
    subst p
    exact (IntegerPolynomialPair.degree_add a b).trans (by omega)
  · have he:=Option.some.inj hp
    subst p
    exact (IntegerPolynomialPair.degree_sub a b).trans (by omega)
  · have he:=Option.some.inj hp
    subst p
    exact (IntegerPolynomialPair.degree_mul a b).trans (by omega)
end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rawPolynomialCircuitValues_degree_bound (n : ℕ) (gates : List RawGate)
    (ps : List (IntegerPolynomialPair n)) (hps : rawPolynomialCircuitValues n gates=some ps) :
    ∀ p ∈ ps,p.degree ≤ 2^gates.length := by
  let step := fun (acc : Option (List (IntegerPolynomialPair n))) (g : RawGate) => do
    let prior ← acc
    let p ← rawPolynomialGateValue n prior g
    return prior++[p]
  have hnone (gs : List RawGate) : gs.foldl step none=none := by
    induction gs with
    | nil => rfl
    | cons g gs ih => exact ih
  have hfold (gs : List RawGate) (prior : List (IntegerPolynomialPair n)) (M : ℕ)
      (hM : 1 ≤ M) (hprior : ∀ p ∈ prior,p.degree ≤ M) (out : List (IntegerPolynomialPair n))
      (hout : gs.foldl step (some prior)=some out) : ∀ p ∈ out,p.degree ≤ 2^gs.length*M := by
    induction gs generalizing prior M out with
    | nil =>
      have he : prior=out := Option.some.inj hout
      subst out
      simpa using hprior
    | cons g gs ih =>
      rw [List.foldl_cons] at hout
      change gs.foldl step ((rawPolynomialGateValue n prior g).bind (fun p => some (prior++[p])))=some out at hout
      cases hg : rawPolynomialGateValue n prior g with
      | none => simp only [hg,Option.bind_none,hnone] at hout;cases hout
      | some q =>
        have hqd:=rawPolynomialGateValue_degree_bound n prior M hM g hprior q hg
        have hnew : ∀ p ∈ prior++[q],p.degree ≤ 2*M := by
          intro p hp
          rcases List.mem_append.mp hp with hp|hp
          · exact (hprior p hp).trans (by omega)
          · have he : p=q := by simpa using hp
            simpa only [he] using hqd
        have hh : gs.foldl step (some (prior++[q]))=some out := by
          simpa only [hg,Option.bind_some] using hout
        intro p hp
        have hb:=ih (prior++[q]) (2*M) (by omega) hnew out hh p hp
        simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hb
  simpa only [mul_one] using hfold gates [] 1 le_rfl (by simp) ps hps

end APSCounting893.Main
end Component_53

section Component_54
namespace APSCounting893.Main
lemma rawPolynomialCircuitOutput_degree_bound (L : ℕ) (gates : List RawGate) (wire : ℕ) :
    (rawPolynomialCircuitOutput L gates wire).degree ≤ 2^gates.length := by
  unfold rawPolynomialCircuitOutput
  cases hv : rawPolynomialCircuitValues L gates with
  | none=>simp [IntegerPolynomialPair.degree]
  | some ps=>
    simp only [Option.getD_some]
    cases hp : ps[wire]? with
    | none=>simp [IntegerPolynomialPair.degree]
    | some p=>
      simp only [Option.getD_some]
      exact rawPolynomialCircuitValues_degree_bound L gates ps hv p (List.mem_of_getElem? hp)
end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decodedPackedPolynomial_typed_coefficient {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (o : Fin C.outputs.length) (hn : n ≤ (C.encode++(C.outputs[o]).bits).length)
    (e : Fin n →₀ ℕ)
    (hE : ∀ i,e i < kroneckerPackingRadix (C.encode++(C.outputs[o]).bits)) :
    (decodedPackedPolynomial (C.encode++(C.outputs[o]).bits)).coeff
      (kroneckerExponent (kroneckerPackingRadix (C.encode++(C.outputs[o]).bits))
        (e.mapDomain (Fin.castLE hn)))=(integerCircuitOutput C o).1.coeff e := by
  let x:=C.encode++(C.outputs[o]).bits
  let f:=Fin.castLE hn
  let P:=rawPolynomialCircuitOutput x.length (decodedPolynomialGates x) (decodedPolynomialWire x)
  have hOut:=decodedPolynomialOutput_rename_typed C hValid hDivFree o hn
  have hDegree:=rawPolynomialCircuitOutput_degree_bound x.length (decodedPolynomialGates x) (decodedPolynomialWire x)
  have hNum : P.1.totalDegree ≤ 2^(decodedPolynomialGates x).length := (le_max_left _ _).trans hDegree
  have hSupport : ∀ a ∈ P.1.support,∀ i,a i < kroneckerPackingRadix x := by
    intro a ha i
    exact Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i ha).trans
      ((MvPolynomial.degreeOf_le_totalDegree P.1 i).trans hNum))
  have hMap : ∀ i,(e.mapDomain f) i < kroneckerPackingRadix x := by
    intro i
    by_cases hi : ∃ j : Fin n,f j=i
    · obtain ⟨j,rfl⟩:=hi
      rw [Finsupp.mapDomain_apply (Fin.castLE_injective hn) e j]
      exact hE j
    · have hz : (e.mapDomain f) i=0 := by
        apply Finsupp.mapDomain_of_notMem_range
        exact hi
      rw [hz]
      unfold kroneckerPackingRadix
      positivity
  change (kroneckerPolynomial (kroneckerPackingRadix x) P.1).coeff _=_
  rw [kroneckerPolynomial_coeff _ (by unfold kroneckerPackingRadix;positivity) P.1 _ hSupport hMap]
  have hnumeq : P.1=MvPolynomial.rename f (integerCircuitOutput C o).1 := congrArg Prod.fst hOut
  rw [hnumeq,MvPolynomial.coeff_rename_mapDomain f (Fin.castLE_injective hn)]
end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
local instance : CharZero CoefficientPresentation.rational.Field := inferInstanceAs (CharZero ℚ)

lemma integerPolynomialEmbedding_C (n : ℕ) (z : ℤ) :
    integerPolynomialEmbedding n (MvPolynomial.C z)=(z : CircuitFunctionField .rational n) := by
  simp [integerPolynomialEmbedding]

lemma integerVariablePair_value {n : ℕ} (i : Fin n) :
    IntegerPolynomialPair.value ((MvPolynomial.X i,1) : IntegerPolynomialPair n) =
      algebraMap (MvPolynomial (Fin n) CoefficientPresentation.rational.Field)
        (CircuitFunctionField .rational n) (MvPolynomial.X i) := by
  simp [IntegerPolynomialPair.value,integerPolynomialEmbedding]

lemma integerConstantPair_den_ne_zero {n : ℕ} (q : ℚ) :
    (MvPolynomial.C (q.den : ℤ) : MvPolynomial (Fin n) ℤ)≠0 := by
  have hn : (q.den : ℤ)≠0 := by exact_mod_cast q.den_pos.ne'
  simpa only [map_zero] using (MvPolynomial.C_injective (Fin n) ℤ).ne hn

lemma integerConstantPair_value {n : ℕ} (cs : List ℚ) :
    IntegerPolynomialPair.value ((MvPolynomial.C (cs.headD 0).num,MvPolynomial.C ((cs.headD 0).den : ℤ)) : IntegerPolynomialPair n) =
      algebraMap (MvPolynomial (Fin n) CoefficientPresentation.rational.Field)
        (CircuitFunctionField .rational n) (MvPolynomial.C (CoefficientPresentation.rational.scalar cs)) := by
  rw [rational_scalar_eq_head]
  simp only [IntegerPolynomialPair.value,integerPolynomialEmbedding_C,Int.cast_natCast]
  let f : CoefficientPresentation.rational.Field →+* CircuitFunctionField .rational n :=
    (algebraMap (MvPolynomial (Fin n) CoefficientPresentation.rational.Field)
      (CircuitFunctionField .rational n)).comp MvPolynomial.C
  have hf : f ((cs.headD 0).num : CoefficientPresentation.rational.Field) /
      f ((cs.headD 0).den : CoefficientPresentation.rational.Field) = f (cs.headD 0) := by
    rw [←map_div₀]
    apply congrArg f
    exact Rat.num_div_den _
  simpa only [map_intCast,map_natCast,f,RingHom.comp_apply] using hf

end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma IntegerPolynomialPair.value_ne_zero_iff {n : ℕ} (p : IntegerPolynomialPair n) (hp : p.2≠0) :
    p.value≠0 ↔ p.1≠0 := by
  constructor
  · intro h hz
    apply h
    simp [value,hz]
  · intro hn
    apply div_ne_zero
    · simpa only [map_zero] using (integerPolynomialEmbedding_injective n).ne hn
    · simpa only [map_zero] using (integerPolynomialEmbedding_injective n).ne hp

lemma integerGateValue_compatible {n : ℕ} (prior : List (IntegerPolynomialPair n))
    (hden : ∀ p ∈ prior,p.2≠0) (g : ArithmeticGate n)
    (v : CircuitFunctionField .rational n) (hv : gateValue .rational (prior.map IntegerPolynomialPair.value) g=some v) :
    ∃ p : IntegerPolynomialPair n,integerGateValue prior g=some p ∧ p.2≠0 ∧ p.value=v := by
  classical
  cases g with
  | «variable» i =>
    refine ⟨(MvPolynomial.X i,1),rfl,one_ne_zero,?_⟩
    simpa only [gateValue,Option.some.injEq,integerVariablePair_value] using hv
  | «constant» cs =>
    refine ⟨(MvPolynomial.C (cs.headD 0).num,MvPolynomial.C ((cs.headD 0).den : ℤ)),rfl,
      integerConstantPair_den_ne_zero _,?_⟩
    rw [integerConstantPair_value]
    exact Option.some.inj hv
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.add q,by simp [integerGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (IntegerPolynomialPair.add_value p q (hden p (List.mem_of_getElem? ha))
      (hden q (List.mem_of_getElem? hb))).trans hv
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.sub q,by simp [integerGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (IntegerPolynomialPair.sub_value p q (hden p (List.mem_of_getElem? ha))
      (hden q (List.mem_of_getElem? hb))).trans hv
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.mul q,by simp [integerGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (IntegerPolynomialPair.mul_value p q).trans hv
  | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    have hqv : q.value≠0 := hv.1
    have hqn : q.1≠0 := (q.value_ne_zero_iff (hden q (List.mem_of_getElem? hb))).mp hqv
    refine ⟨p.div q,by simp [integerGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) hqn,?_⟩
    have heq : p.value/q.value=v := hv.2
    exact (IntegerPolynomialPair.div_value p q).trans heq

end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma integerCircuitValues_of_success {n : ℕ} (C : ArithmeticCircuit n)
    (values : List (CircuitFunctionField .rational n)) (hv : circuitValues .rational C=some values) :
    ∃ ps : List (IntegerPolynomialPair n),integerCircuitValues C=some ps ∧
      (∀ p ∈ ps,p.2≠0) ∧ ps.map IntegerPolynomialPair.value=values := by
  let actualStep := fun (acc : Option (List (CircuitFunctionField .rational n))) (g : ArithmeticGate n) => do
    let prior ← acc
    let v ← gateValue .rational prior g
    return prior++[v]
  let intStep := fun (acc : Option (List (IntegerPolynomialPair n))) (g : ArithmeticGate n) => do
    let prior ← acc
    let p ← integerGateValue prior g
    return prior++[p]
  have hfold (gs : List (ArithmeticGate n)) (ps : List (IntegerPolynomialPair n))
      (hden : ∀ p ∈ ps,p.2≠0) (vs : List (CircuitFunctionField .rational n))
      (hvs : gs.foldl actualStep (some (ps.map IntegerPolynomialPair.value))=some vs) :
      ∃ qs : List (IntegerPolynomialPair n),gs.foldl intStep (some ps)=some qs ∧
        (∀ q ∈ qs,q.2≠0) ∧ qs.map IntegerPolynomialPair.value=vs := by
    induction gs generalizing ps vs with
    | nil => exact ⟨ps,rfl,hden,Option.some.inj hvs⟩
    | cons g gs ih =>
      rw [List.foldl_cons] at hvs ⊢
      change gs.foldl actualStep ((gateValue .rational (ps.map IntegerPolynomialPair.value) g).bind
        (fun v => some (ps.map IntegerPolynomialPair.value++[v])))=some vs at hvs
      cases hg : gateValue .rational (ps.map IntegerPolynomialPair.value) g with
      | none =>
        have hnone : ∀ gs : List (ArithmeticGate n),gs.foldl actualStep none=none := by
          intro gs
          induction gs with
          | nil => rfl
          | cons g gs ih => exact ih
        simp only [hg,Option.bind_none,hnone] at hvs
        cases hvs
      | some v =>
        obtain ⟨p,hp,hpd,hpv⟩:=integerGateValue_compatible ps hden g v hg
        have hnew : ∀ q ∈ ps++[p],q.2≠0 := by
          intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact hden q hq
          · have he : q=p := by simpa using hq
            simpa only [he] using hpd
        have heq : (ps++[p]).map IntegerPolynomialPair.value=ps.map IntegerPolynomialPair.value++[v] := by
          simp only [List.map_append,List.map_cons,List.map_nil,hpv]
        have hvs' : gs.foldl actualStep (some ((ps++[p]).map IntegerPolynomialPair.value))=some vs := by
          rw [heq]
          simpa only [hg,Option.bind_some] using hvs
        obtain ⟨qs,hqs,hqd,hqv⟩:=ih (ps++[p]) hnew vs hvs'
        refine ⟨qs,?_,hqd,hqv⟩
        change gs.foldl intStep ((integerGateValue ps g).bind (fun p => some (ps++[p])))=some qs
        simpa only [hp,Option.bind_some] using hqs
  exact hfold C.gates [] (by simp) values hv

end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_fraction_value {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit P C) (values : List (CircuitFunctionField P n))
    (hv : circuitValues P C=some values) (j : Fin C.outputs.length) :
    algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) (circuitPolynomials P C j)=
      (values[C.outputs[j]]?).getD 0 := by
  classical
  obtain ⟨vs,hvs,hout⟩:=hvalid.2
  have heq : vs=values := Option.some.inj (hvs.symm.trans hv)
  subst vs
  obtain ⟨v,f,hget,hf⟩:=hout C.outputs[j] (List.getElem_mem _)
  let z:=((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  have hz : z=v := by
    dsimp only [z]
    rw [hv]
    change (values[C.outputs[j]]?).getD 0=v
    rw [hget]
    rfl
  have hex : ∃ f : MvPolynomial (Fin n) P.Field,algebraMap _ (CircuitFunctionField P n) f=z :=
    ⟨f,hf.trans hz.symm⟩
  have hh : algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) (circuitPolynomials P C j)=z := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  simpa only [z,hv,Option.getD_some] using hh

end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma integerCircuitValues_degree_bound {n : ℕ} (C : ArithmeticCircuit n)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,p.degree ≤ 2^C.gates.length := by
  let step := fun (acc : Option (List (IntegerPolynomialPair n))) (g : ArithmeticGate n) => do
    let prior ← acc
    let p ← integerGateValue prior g
    return prior++[p]
  have hnone (gs : List (ArithmeticGate n)) : gs.foldl step none=none := by
    induction gs with
    | nil => rfl
    | cons g gs ih => exact ih
  have hfold (gs : List (ArithmeticGate n)) (prior : List (IntegerPolynomialPair n)) (M : ℕ)
      (hM : 1 ≤ M) (hprior : ∀ p ∈ prior,p.degree ≤ M) (out : List (IntegerPolynomialPair n))
      (hout : gs.foldl step (some prior)=some out) : ∀ p ∈ out,p.degree ≤ 2^gs.length*M := by
    induction gs generalizing prior M out with
    | nil =>
      have he : prior=out := Option.some.inj hout
      subst out
      simpa using hprior
    | cons g gs ih =>
      rw [List.foldl_cons] at hout
      change gs.foldl step ((integerGateValue prior g).bind (fun p => some (prior++[p])))=some out at hout
      cases hg : integerGateValue prior g with
      | none => simp only [hg,Option.bind_none,hnone] at hout;cases hout
      | some q =>
        have hqd:=integerGateValue_degree_bound prior M hM hprior g q hg
        have hnew : ∀ p ∈ prior++[q],p.degree ≤ 2*M := by
          intro p hp
          rcases List.mem_append.mp hp with hp|hp
          · exact (hprior p hp).trans (by omega)
          · have he : p=q := by simpa using hp
            simpa only [he] using hqd
        have hh : gs.foldl step (some (prior++[q]))=some out := by
          simpa only [hg,Option.bind_some] using hout
        intro p hp
        have hb:=ih (prior++[q]) (2*M) (by omega) hnew out hh p hp
        simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hb
  simpa only [mul_one] using hfold C.gates [] 1 le_rfl (by simp) ps hps

end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma integerCircuitOutput_spec {n : ℕ} (C : ArithmeticCircuit n) (hvalid : ValidCircuit .rational C)
    (j : Fin C.outputs.length) :
    (integerCircuitOutput C j).2≠0 ∧
      (integerCircuitOutput C j).value=
        algebraMap (MvPolynomial (Fin n) CoefficientPresentation.rational.Field)
          (CircuitFunctionField .rational n) (circuitPolynomials .rational C j) := by
  obtain ⟨values,hv,hout⟩:=hvalid.2
  obtain ⟨ps,hps,hden,hmap⟩:=integerCircuitValues_of_success C values hv
  obtain ⟨v,f,hget,hf⟩:=hout C.outputs[j] (List.getElem_mem _)
  have hchosen:=circuitPolynomials_fraction_value .rational C hvalid values hv j
  rw [←hmap,List.getElem?_map] at hget hchosen
  cases hp : ps[C.outputs[j]]? with
  | none => simp only [hp,Option.map_none] at hget;cases hget
  | some p =>
    have hlookup : integerCircuitOutput C j=p := by simp only [integerCircuitOutput,hps,Option.getD_some,hp]
    rw [hlookup]
    refine ⟨hden p (List.mem_of_getElem? hp),?_⟩
    simpa only [hp,Option.map_some,Option.getD_some] using hchosen.symm

lemma integerCircuitOutput_degree_bound {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (j : Fin C.outputs.length) :
    (integerCircuitOutput C j).degree ≤ 2^C.gates.length := by
  obtain ⟨values,hv,hout⟩:=hvalid.2
  obtain ⟨ps,hps,hden,hmap⟩:=integerCircuitValues_of_success C values hv
  obtain ⟨v,f,hget,hf⟩:=hout C.outputs[j] (List.getElem_mem _)
  rw [←hmap,List.getElem?_map] at hget
  cases hp : ps[C.outputs[j]]? with
  | none => simp only [hp,Option.map_none] at hget;cases hget
  | some p =>
    have hlookup : integerCircuitOutput C j=p := by simp only [integerCircuitOutput,hps,Option.getD_some,hp]
    rw [hlookup]
    exact integerCircuitValues_degree_bound C ps hps p (List.mem_of_getElem? hp)

end APSCounting893.Main
end Component_61

section Component_62
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
local instance : CharZero CoefficientPresentation.rational.Field := inferInstanceAs (CharZero ℚ)

lemma integerFraction_constant_den_coefficients {n : ℕ} (p : IntegerPolynomialPair n)
    (d : ℕ) (hd : 0 < d) (hDen : p.2=MvPolynomial.C (d : ℤ))
    (f : MvPolynomial (Fin n) CoefficientPresentation.rational.Field)
    (hValue : p.value=algebraMap (MvPolynomial (Fin n) CoefficientPresentation.rational.Field) (CircuitFunctionField .rational n) f) :
    ∀ e,f.coeff e=((p.1.coeff e : ℤ) : CoefficientPresentation.rational.Field)/(d : CoefficientPresentation.rational.Field) := by
  let phi : MvPolynomial (Fin n) CoefficientPresentation.rational.Field →+* CircuitFunctionField .rational n := algebraMap _ _
  have hInjective : Function.Injective phi := IsFractionRing.injective _ _
  have hdq : (d : CoefficientPresentation.rational.Field)≠0 := by exact_mod_cast hd.ne'
  have hD : phi (MvPolynomial.C (d : CoefficientPresentation.rational.Field))≠0 := by
    apply (map_ne_zero_iff phi hInjective).mpr
    simpa only [map_zero] using (MvPolynomial.C_injective (Fin n) CoefficientPresentation.rational.Field).ne hdq
  have hv : phi (MvPolynomial.map (Int.castRingHom CoefficientPresentation.rational.Field) p.1)/phi (MvPolynomial.C (d : CoefficientPresentation.rational.Field))=phi f := by
    simpa only [IntegerPolynomialPair.value,integerPolynomialEmbedding,hDen,MvPolynomial.map_C,
      Int.coe_castRingHom,Int.cast_natCast,RingHom.comp_apply,phi] using hValue
  have hn : MvPolynomial.map (Int.castRingHom CoefficientPresentation.rational.Field) p.1=f*MvPolynomial.C (d : CoefficientPresentation.rational.Field) := by
    apply hInjective
    rw [map_mul]
    exact (div_eq_iff hD).mp hv
  intro e
  rw [mul_comm f (MvPolynomial.C (d : CoefficientPresentation.rational.Field))] at hn
  have hc := congrArg (fun P : MvPolynomial (Fin n) CoefficientPresentation.rational.Field=>P.coeff e) hn
  simp only [MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul,Int.coe_castRingHom] at hc
  exact (eq_div_iff hdq).mpr (by simpa only [mul_comm] using hc.symm)
end APSCounting893.Main
end Component_62

section Component_63
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rawPolynomialGateValue_constant_denominator (L : ℕ) (prior : List (IntegerPolynomialPair L))
    (hPrior : ∀ p ∈ prior,∃ d : ℕ,p.2=MvPolynomial.C (d : ℤ))
    (g : RawGate) (p : IntegerPolynomialPair L) (hp : rawPolynomialGateValue L prior g=some p) :
    ∃ d : ℕ,p.2=MvPolynomial.C (d : ℤ) := by
  by_cases h0 : g.1=0
  · unfold rawPolynomialGateValue at hp
    rw [if_pos h0] at hp
    split_ifs at hp with hVar <;> have he:=Option.some.inj hp <;> subst p
    all_goals exact ⟨1,by simp⟩
  by_cases h1 : g.1=1
  · unfold rawPolynomialGateValue at hp
    rw [if_neg h0,if_pos h1] at hp
    have he:=Option.some.inj hp
    subst p
    exact ⟨g.2.2.1,rfl⟩
  unfold rawPolynomialGateValue at hp
  rw [if_neg h0,if_neg h1] at hp
  cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;>
    simp only [ha,hb,Option.bind_none,Option.bind_some] at hp
  all_goals try contradiction
  rename_i a b
  obtain ⟨dA,hA⟩:=hPrior a (List.mem_of_getElem? ha)
  obtain ⟨dB,hB⟩:=hPrior b (List.mem_of_getElem? hb)
  split_ifs at hp with h2 h3 <;> have he:=Option.some.inj hp <;> subst p
  all_goals refine ⟨dA*dB,?_⟩
  all_goals simp only [IntegerPolynomialPair.add,IntegerPolynomialPair.sub,IntegerPolynomialPair.mul,
    hA,hB,map_mul,Nat.cast_mul]
end APSCounting893.Main
end Component_63

section Component_64
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rawPolynomialCircuitValues_constant_denominators (n : ℕ) (gates : List RawGate)
    (ps : List (IntegerPolynomialPair n)) (hps : rawPolynomialCircuitValues n gates=some ps) :
    ∀ p ∈ ps,∃ d : ℕ,p.2=MvPolynomial.C (d : ℤ) := by
  let step := fun (acc : Option (List (IntegerPolynomialPair n))) (g : RawGate) => do
    let prior ← acc
    let p ← rawPolynomialGateValue n prior g
    return prior++[p]
  have hnone (gs : List RawGate) : gs.foldl step none=none := by
    induction gs with
    | nil=>rfl
    | cons g gs ih=>exact ih
  have hfold (gs : List RawGate)
      (prior : List (IntegerPolynomialPair n))
      (hPrior : ∀ p ∈ prior,∃ d : ℕ,p.2=MvPolynomial.C (d : ℤ))
      (out : List (IntegerPolynomialPair n)) (hout : gs.foldl step (some prior)=some out) :
      ∀ p ∈ out,∃ d : ℕ,p.2=MvPolynomial.C (d : ℤ) := by
    induction gs generalizing prior out with
    | nil =>
      have he := Option.some.inj hout
      subst out
      exact hPrior
    | cons g gs ih =>
      rw [List.foldl_cons] at hout
      change gs.foldl step ((rawPolynomialGateValue n prior g).bind (fun p=>some (prior++[p])))=some out at hout
      cases hg : rawPolynomialGateValue n prior g with
      | none => simp only [hg,Option.bind_none,hnone] at hout;cases hout
      | some q =>
        have hq := rawPolynomialGateValue_constant_denominator n prior hPrior g q hg
        have hNew : ∀ p ∈ prior++[q],∃ d : ℕ,p.2=MvPolynomial.C (d : ℤ) := by
          intro p hp
          rcases List.mem_append.mp hp with hp|hp
          · exact hPrior p hp
          · have he : p=q := by simpa using hp
            simpa only [he] using hq
        apply ih (prior++[q]) hNew out
        simpa only [hg,Option.bind_some] using hout
  exact hfold gates [] (by simp) ps hps
end APSCounting893.Main
end Component_64

section Component_65
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rawPolynomialCircuitOutput_constant_denominator (L : ℕ) (gates : List RawGate) (wire : ℕ) :
    ∃ d : ℕ,(rawPolynomialCircuitOutput L gates wire).2=MvPolynomial.C (d : ℤ) := by
  unfold rawPolynomialCircuitOutput
  cases hv : rawPolynomialCircuitValues L gates with
  | none=>exact ⟨1,by simp⟩
  | some ps=>
    simp only [Option.getD_some]
    cases hp : ps[wire]? with
    | none=>exact ⟨1,by simp⟩
    | some p=>
      simp only [Option.getD_some]
      exact rawPolynomialCircuitValues_constant_denominators L gates ps hv p (List.mem_of_getElem? hp)
lemma rawOutputDenominator_spec (L : ℕ) (gates : List RawGate) (wire : ℕ) :
    (rawPolynomialCircuitOutput L gates wire).2=MvPolynomial.C (rawOutputDenominator L gates wire : ℤ) := by
  obtain ⟨d,hd⟩:=rawPolynomialCircuitOutput_constant_denominator L gates wire
  unfold rawOutputDenominator
  rw [hd]
  simp only [MvPolynomial.coeff_C,ite_true,Int.toNat_natCast]
end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decodedIntegerDenominator_typed_spec {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (o : Fin C.outputs.length) (hn : n ≤ (C.encode++(C.outputs[o]).bits).length) :
    0 < decodedIntegerDenominator (C.encode++(C.outputs[o]).bits) ∧
      (integerCircuitOutput C o).2=
        MvPolynomial.C (decodedIntegerDenominator (C.encode++(C.outputs[o]).bits) : ℤ) := by
  let x:=C.encode++(C.outputs[o]).bits
  let f:=Fin.castLE hn
  have hOut:=decodedPolynomialOutput_rename_typed C hValid hDivFree o hn
  have hs:=rawOutputDenominator_spec x.length (decodedPolynomialGates x) (decodedPolynomialWire x)
  change (rawPolynomialCircuitOutput x.length (decodedPolynomialGates x) (decodedPolynomialWire x)).2=
    MvPolynomial.C (decodedIntegerDenominator x : ℤ) at hs
  rw [hOut] at hs
  change MvPolynomial.rename f (integerCircuitOutput C o).2=
    MvPolynomial.C (decodedIntegerDenominator x : ℤ) at hs
  have hpd:(integerCircuitOutput C o).2=MvPolynomial.C (decodedIntegerDenominator x : ℤ) :=
    MvPolynomial.rename_injective f (Fin.castLE_injective hn)
      (by simpa only [MvPolynomial.rename_C] using hs)
  refine ⟨Nat.pos_of_ne_zero ?_,hpd⟩
  intro hz
  have hh:=(integerCircuitOutput_spec C hValid o).1
  apply hh
  rw [hpd,hz]
  simp
lemma circuitOutput_coeff_from_decoded_denominator {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (o : Fin C.outputs.length) (hn : n ≤ (C.encode++(C.outputs[o]).bits).length) (e : Fin n →₀ ℕ) :
    (circuitPolynomials .rational C o).coeff e=
      (((integerCircuitOutput C o).1.coeff e : ℤ) : CoefficientPresentation.rational.Field)/
        (decodedIntegerDenominator (C.encode++(C.outputs[o]).bits) : CoefficientPresentation.rational.Field) := by
  obtain ⟨hd,hpd⟩:=decodedIntegerDenominator_typed_spec C hValid hDivFree o hn
  exact integerFraction_constant_den_coefficients (integerCircuitOutput C o)
    (decodedIntegerDenominator (C.encode++(C.outputs[o]).bits)) hd hpd
    (circuitPolynomials .rational C o) (integerCircuitOutput_spec C hValid o).2 e
end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma decodedPackedPolynomial_degree_bound (x : Word) : (decodedPackedPolynomial x).natDegree < kroneckerPackingCount x := coefficient_source_bits_in_ch.2.2.2.2.1 x
end APSCounting893.Main
end Component_67

section Component_68
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def typedCoefficientRoot {n : ℕ} (C : ArithmeticCircuit n) (o : Fin C.outputs.length)
    (hn : n ≤ (C.encode++(C.outputs[o]).bits).length) (e : Fin n →₀ ℕ) : Word := by
  classical
  let x:=C.encode++(C.outputs[o]).bits
  let q:=if (∀ i,e i < kroneckerPackingRadix x)
    then kroneckerExponent (kroneckerPackingRadix x) (e.mapDomain (Fin.castLE hn))
    else kroneckerPackingCount x
  exact frame x++q.bits
lemma typedCoefficientRecovery {n : ℕ} (rho : Word → RationalPair)
    (hRho : ∀ x,(rho x).value=
      (((decodedPackedPolynomial (unframe x)).coeff (ofBits (dropFrame x)) : ℤ) : ℚ)/
        (decodedIntegerDenominator (unframe x) : ℚ))
    (C : ArithmeticCircuit n) (hValid : ValidCircuit .rational C)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (o : Fin C.outputs.length) (hn : n ≤ (C.encode++(C.outputs[o]).bits).length) (e : Fin n →₀ ℕ) :
    (rho (typedCoefficientRoot C o hn e)).value=(circuitPolynomials .rational C o).coeff e := by
  classical
  let x:=C.encode++(C.outputs[o]).bits
  have hCoeff:=circuitOutput_coeff_from_decoded_denominator C hValid hDivFree o hn e
  unfold typedCoefficientRoot
  dsimp only
  rw [hRho]
  simp only [unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  by_cases hE : ∀ i,e i < kroneckerPackingRadix x
  · rw [if_pos hE,decodedPackedPolynomial_typed_coefficient C hValid hDivFree o hn e hE]
    exact hCoeff.symm
  · rw [if_neg hE]
    have hZero : (integerCircuitOutput C o).1.coeff e=0 := by
      by_contra hNZ
      have hMem: e ∈ (integerCircuitOutput C o).1.support := MvPolynomial.mem_support_iff.mpr hNZ
      have hDegree:=integerCircuitOutput_degree_bound C hValid o
      have hNum : (integerCircuitOutput C o).1.totalDegree ≤ 2^C.gates.length := (le_max_left _ _).trans hDegree
      have hK : kroneckerPackingRadix x=2^C.gates.length+1 := by
        unfold kroneckerPackingRadix
        rw [decodedPolynomialGates_typed C hValid]
        simp only [List.length_map]
      apply hE
      intro i
      rw [hK]
      exact Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i hMem).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ i).trans hNum))
    have hPolyZero : (decodedPackedPolynomial x).coeff (kroneckerPackingCount x)=0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (decodedPackedPolynomial_degree_bound x)
    rw [hPolyZero]
    rw [hCoeff,hZero]
    simp
    all_goals rfl
end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma decodeCoefficientExponentVector_code (a : Word) (ds : List ℕ) :
    coefficientExponentVector (frame a++encodeList encodeNat ds)=ds := by
  have hd : decoderList decodeNat (encodeList encodeNat ds)=some (ds,[]) := by
    simpa using decoderList_mapped_code decodeNat encodeNat id ds
      (fun a _ rest=>decodeNat_code a rest) (fun a _=>by simp [encodeNat]) []
  unfold coefficientExponentVector
  rw [dropFrame_frame_append,hd]
  rfl
lemma coefficientQueryTransform_typed {n : ℕ} (C : ArithmeticCircuit n) (o : Fin C.outputs.length)
    (hn : n ≤ (C.encode++(C.outputs[o]).bits).length) (e : Fin n →₀ ℕ) :
    coefficientQueryTransform
      (frame (C.encode++(C.outputs[o]).bits)++encodeList encodeNat (List.ofFn (fun i=>e i)))=
      typedCoefficientRoot C o hn e := by
  classical
  unfold coefficientQueryTransform coefficientQueryIndex typedCoefficientRoot
  simp only [unframe_frame_append,decodeCoefficientExponentVector_code,List.length_ofFn]
  rw [if_pos hn]
  have hAll : (List.ofFn (fun i=>e i)).all (fun v=>decide
      (v < kroneckerPackingRadix (C.encode++(C.outputs[o]).bits)))=
      decide (∀ i,e i < kroneckerPackingRadix (C.encode++(C.outputs[o]).bits)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_ofFn,decide_eq_true_eq]
    aesop
  rw [hAll]
  by_cases hE : ∀ i,e i < kroneckerPackingRadix (C.encode++(C.outputs[o]).bits)
  · have hb : decide (∀ i,e i < kroneckerPackingRadix (C.encode++(C.outputs[o]).bits))=true :=
      decide_eq_true hE
    rw [if_pos hb,if_pos hE,ofDigits_ofFn_kronecker,kroneckerExponent_castLE]
  · have hb : ¬decide (∀ i,e i < kroneckerPackingRadix (C.encode++(C.outputs[o]).bits))=true := by
      intro hh
      exact hE (of_decide_eq_true hh)
    rw [if_neg hb,if_neg hE]
end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma coefficientQueryIndex_bound (w : Word) : coefficientQueryIndex w ≤ kroneckerPackingCount (unframe w) := by
  unfold coefficientQueryIndex
  dsimp only
  split_ifs with hLen hAll
  · have hB : 1 < kroneckerPackingRadix (unframe w) := by
      unfold kroneckerPackingRadix
      have hh : 0 < 2^(decodedPolynomialGates (unframe w)).length := by positivity
      omega
    have hDs : ∀ v ∈ coefficientExponentVector w,v < kroneckerPackingRadix (unframe w) := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using hAll
    exact (Nat.ofDigits_lt_base_pow_length hB hDs).le.trans
      (Nat.pow_le_pow_right hB.le hLen)
  · exact le_rfl
  · exact le_rfl
lemma coefficientQueryTransform_length_bound (w : Word) :
    (coefficientQueryTransform w).length ≤ 2*(unframe w).length+1+
      (kroneckerPackingCount (unframe w)).bits.length := by
  have hh:=Nat.size_le_size (coefficientQueryIndex_bound w)
  unfold coefficientQueryTransform
  simp only [List.length_append,length_frame]
  simpa only [←Nat.size_eq_bits_len] using Nat.add_le_add_left hh (2*(unframe w).length+1)
end APSCounting893.Main
end Component_70

section Component_71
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
end Component_71

section Component_72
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
end Component_72

section Component_73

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
end Component_73

section Component_74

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
end Component_74

section Component_75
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
end Component_75

section Component_76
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
end Component_76

section Component_77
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
end Component_77

section Component_78
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def naturalLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let witnessWord := Turing.MultiTapeTM.dropFrame z
  if ofBits (Turing.MultiTapeTM.dropFrame whole) < ofBits witnessWord then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++witnessWord
  else [true,false]

lemma native_naturalLessQuery : ComputableTidilyInPolyTime naturalLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have ht := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hv := bitsToNat.comp hw
  have hcmp := binary_lt' ht hv
  have hdomain := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hyes := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hdomain) hw)
  have hh := ite_decide hcmp hyes (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalLessQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w)) ↔
      ofBits (Turing.MultiTapeTM.dropFrame z) < ofBits w ∧
        F (Turing.MultiTapeTM.unframe z)=ofBits w := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalLessQuery,unframe_frame_append,dropFrame_frame_append]
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame z) < ofBits w
  · simp [h,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp [h,taggedOracle]

end APSCounting893.Main
end Component_78

section Component_79
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

def smallSumQuery (a b c d : ℕ) (z : Word) : Word :=
  let countInput := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe countInput
  let w := Turing.MultiTapeTM.dropFrame z
  let r := polyBound a b x.length
  let s := polyBound c d x.length
  if r+s ≤ w.length ∧ (w.drop (r+s)).all (!·)=true then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.frame x++w.take r)++
      (w.drop r).take s
  else [true,false]

lemma native_smallSumQuery (a b c d : ℕ) : ComputableTidilyInPolyTime
    (smallSumQuery a b c d) encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have hn := length_bits.comp hx
  have hr := (native_polyBound_unary a b).comp hn
  have hs := (native_polyBound_unary c d).comp hn
  have htotal := unary_add.comp (hr.prod hs)
  have hlength := length_bits.comp hw
  have hlengthok := unary_le' htotal hlength
  have hpad := bitsDropWithInput hw htotal
  have hbitsok := allWithEncoding (encA:=encBool) (encL:=encBits)
    (bool_not.comp (snd encBits encBool)) (id' (encIn:=encBits)) hpad
  have hguard := decide_and hlengthok (decide_eq' hbitsok (const true))
  have hindex := bitsTakeWithInput hw hr
  have hvalue := bitsTakeWithInput (bitsDropWithInput hw hr) hs
  have hterm := bitsAppend ((bitsFrame encBits).comp hx) hindex
  have hquery := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hterm) hvalue)
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

end APSCounting893.Main
end Component_79

section Component_80
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def indexedNaturalProduct (F : Word → ℕ) (a b : ℕ) (x : Word) : ℕ :=
  ∏ i : Fin (2^polyBound a b x.length),F (frame x++lowBits (polyBound a b x.length) i.val)

def implicitProductHeight (a b c d : ℕ) (x : Word) : ℕ :=
  2^(polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length)+1

lemma native_implicitProductHeight (a b c d : ℕ) :
    ComputableTidilyInPolyTime (implicitProductHeight a b c d) encBits encNat := by
  have hr := (native_polyBound_unary a b).comp length_bits
  have hs := (native_polyBound_unary (c*(a+4)^d) ((b+1)*d)).comp length_bits
  have hu := unary_add.comp (hr.prod hs)
  exact (binary_add' (binary_two_pow.comp hu) (const 1)).of_enc_eq
    (fun x => by unfold implicitProductHeight;rfl)

lemma indexedNaturalProduct_height (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ x,indexedNaturalProduct F a b x < 2^implicitProductHeight a b c d x := by
  intro x
  let r := polyBound a b x.length
  let s := polyBound (c*(a+4)^d) ((b+1)*d) x.length
  have hterm : ∀ i : Fin (2^r),F (frame x++lowBits r i.val) ≤ 2^(2^s) := by
    intro i
    have hlen : (frame x++lowBits r i.val).length+1 ≤ (a+4)*(x.length+1)^(b+1) := by
      have hpow : x.length+1 ≤ (x.length+1)^(b+1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length+1) (by omega : 1 ≤ b+1)
      have hr : r ≤ a*(x.length+1)^(b+1) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
      simp only [List.length_append,length_frame,length_lowBits]
      nlinarith
    have hclock : polyBound c d (frame x++lowBits r i.val).length  ≤  s := by
      have hh := Nat.pow_le_pow_left hlen d
      rw [mul_pow,←pow_mul] at hh
      dsimp only [polyBound,s]
      nlinarith
    apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hF (frame x++lowBits r i.val))).le.trans
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hclock)
  have hprod : indexedNaturalProduct F a b x ≤ 2^(2^(r+s)) := by
    have hh := Finset.prod_le_prod' (s:=Finset.univ) (fun i hi => hterm i)
    change (∏ i : Fin (2^r),F (frame x++lowBits r i.val)) ≤ _
    calc
      _  ≤  ∏ _ : Fin (2^r),2^(2^s) := hh
      _ = 2^(2^s*2^r) := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]
      _ = _ := by rw [←pow_add,Nat.add_comm s r]
  apply hprod.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  change 2^(r+s) < 2^(r+s)+1
  omega


lemma indexedNaturalProduct_exponential_bits (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ x,(indexedNaturalProduct F a b x).bits.length ≤ 
      2^polyBound (a+c*(a+4)^d+1) (max b ((b+1)*d)) x.length := by
  intro x
  have hvalue := indexedNaturalProduct_height F a b c d hF x
  have hsize : (indexedNaturalProduct F a b x).bits.length ≤ implicitProductHeight a b c d x :=
    by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hvalue
  apply hsize.trans
  let U := (x.length+1)^(max b ((b+1)*d))
  have hU : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  have hr : polyBound a b x.length ≤ a*U :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hs : polyBound (c*(a+4)^d) ((b+1)*d) x.length ≤ c*(a+4)^d*U :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hclock : polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length+1 ≤ 
      polyBound (a+c*(a+4)^d+1) (max b ((b+1)*d)) x.length := by
    change _ ≤ (a+c*(a+4)^d+1)*U
    nlinarith
  unfold implicitProductHeight
  apply (show 2^(polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length)+1 ≤ 
      2^(polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length+1) by
    rw [pow_succ]
    have hp := Nat.one_le_pow (polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length) 2 (by decide)
    omega).trans
  exact Nat.pow_le_pow_right (by decide) hclock

end APSCounting893.Main
end Component_80

section Component_81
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
end Component_81

section Component_82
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
end Component_82

section Component_83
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
end Component_83

section Component_84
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
end Component_84

section Component_85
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
end Component_85

section Component_86
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def carriedProductSource (a b : ℕ) (z : Word) : Word :=
  let ctx := unframe z
  let i := ofBits (dropFrame z)
  if ctx.headD false then ctx.tail
  else frame ctx.tail++lowBits (polyBound a b ctx.tail.length) i
def carriedProductActive (a b : ℕ) (z : Word) : Bool :=
  let ctx := unframe z
  let i := ofBits (dropFrame z)
  if ctx.headD false then decide (i=0)
  else decide (i < 2^polyBound a b ctx.tail.length)
def carriedProductTerm (F : Word → ℕ) (a b : ℕ) (z : Word) : ℕ :=
  if carriedProductActive a b z then F (carriedProductSource a b z) else 1

lemma native_carriedProductSource (a b : ℕ) :
    ComputableTidilyInPolyTime (carriedProductSource a b) encBits encBits := by
  have hc := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hc
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hr := (native_polyBound_unary a b).comp (length_bits.comp ht)
  have hbody := bitsAppend ((bitsFrame encBits).comp ht) (bitsLow hr hi)
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hc
  exact (hm.cond ht hbody).of_enc_eq (fun z => by unfold carriedProductSource;rfl)
lemma native_carriedProductActive (a b : ℕ) :
    ComputableTidilyInPolyTime (carriedProductActive a b) encBits encBool := by
  have hc := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hc
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hr := (native_polyBound_unary a b).comp (length_bits.comp ht)
  have hbound := binary_two_pow.comp hr
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hc
  exact (hm.cond (decide_eq' hi (const 0)) (binary_lt' hi hbound)).of_enc_eq
    (fun z => by unfold carriedProductActive;rfl)

def carriedProductBitQuery (a b : ℕ) (q : Word × ℕ) : Word :=
  if carriedProductActive a b q.1 then
    [false,false]++naturalBitQuery (carriedProductSource a b q.1) q.2
  else [true,(1 : ℕ).testBit q.2]

lemma native_carriedProductBitQuery (a b : ℕ) :
    ComputableTidilyInPolyTime (carriedProductBitQuery a b) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hsource := (native_carriedProductSource a b).comp hi.fst'
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hsource) (native_graph_encodeNat.comp hi.snd'))
  have hunit := bitsCons (const true) (bitsCons (native_binary_bit_read.comp ((const 1).prod hi.snd')) (const []))
  exact (((native_carriedProductActive a b).comp hi.fst').cond hquery hunit).of_enc_eq (fun q => rfl)

lemma carriedProductBitQuery_correct (F : Word → ℕ) (a b : ℕ) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (carriedProductBitQuery a b (x,k)) ↔
      (carriedProductTerm F a b x).testBit k=true := by
  unfold carriedProductBitQuery carriedProductTerm
  split_ifs <;> simp only [List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]

lemma AtCHLevel.carried_product_term_bits {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (a b : ℕ) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedProductTerm F a b)) :=
  hF.native_bit_oracle_transform (carriedProductBitQuery a b) (native_carriedProductBitQuery a b)
    (carriedProductBitQuery_correct F a b)

lemma carriedProductTerm_carry (F : Word → ℕ) (a b : ℕ) (x i : Word) :
    carriedProductTerm F a b (frame (true::x)++i)=if ofBits i=0 then F x else 1 := by
  simp only [carriedProductTerm,carriedProductActive,carriedProductSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,ite_true,decide_eq_true_eq]

lemma carriedProductTerm_compute (F : Word → ℕ) (a b : ℕ) (x i : Word) :
    carriedProductTerm F a b (frame (false::x)++i)=
      if ofBits i < 2^polyBound a b x.length then F (frame x++lowBits (polyBound a b x.length) (ofBits i)) else 1 := by
  simp only [carriedProductTerm,carriedProductActive,carriedProductSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,decide_eq_true_eq]

end APSCounting893.Main
end Component_86

section Component_87
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma carriedProductTerm_exponential_height (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(carriedProductTerm F a b x).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := (native_carriedProductSource a b).polyBounded_length.exists_le
  have hs : ∀ x,(carriedProductSource a b x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hsource : (carriedProductSource a b x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hs x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (carriedProductSource a b x).length≤
      polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hsource d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  unfold carriedProductTerm
  split_ifs
  · exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
  · change 1 ≤ 2^polyBound (c*(u+1)^d) (v*d) x.length
    exact Nat.one_le_pow _ _ (by decide)

end APSCounting893.Main
end Component_87

section Component_88
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_88

section Component_89
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturals_equal_iff_bounded_word_bits (a b p : ℕ)
    (ha : a.bits.length ≤ p) (hb : b.bits.length ≤ p) :
    a=b ↔ ∀ w : Word,w.length=p → a.testBit (ofBits w)=b.testBit (ofBits w) := by
  constructor
  · intro h;rw [h];simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < 2^p
    · have hw := h (Cslib.BitString.lowBits p q) (Cslib.BitString.length_lowBits _ _)
      simpa only [ofBits_eq_lsbValue,Cslib.BitString.lsbValue_lowBits hq] using hw
    · have hpq : p ≤ q := by
        have hpp : p ≤ 2^p := Nat.lt_two_pow_self.le
        omega
      have haa : a < 2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using ha.trans hpq))
      have hbb : b < 2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb.trans hpq))
      rw [Nat.testBit_eq_false_of_lt haa,Nat.testBit_eq_false_of_lt hbb]

lemma graph_bit_clock_bounds (F : Word → ℕ) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound a b x.length) (z : Word) :
    (F (Turing.MultiTapeTM.unframe z)).bits.length ≤ polyBound (a+1) (b+1) z.length ∧
      (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length ≤ polyBound (a+1) (b+1) z.length := by
  have hlen := length_unframe_add_dropFrame_le z
  have hword := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame z)
  have hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length ≤ (Turing.MultiTapeTM.dropFrame z).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hword
  have hp : z.length+1 ≤ (z.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=z.length+1) (by omega) (show 1 ≤ b+1 by omega)
  have hpow : ((Turing.MultiTapeTM.unframe z).length+1)^b ≤ (z.length+1)^(b+1) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  constructor
  · apply (hF _).trans
    change a*((Turing.MultiTapeTM.unframe z).length+1)^b ≤ (a+1)*(z.length+1)^(b+1)
    exact Nat.mul_le_mul (Nat.le_succ a) hpow
  · apply hv.trans
    change _ ≤ (a+1)*(z.length+1)^(b+1)
    nlinarith

end APSCounting893.Main
end Component_89

section Component_90
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortGraphBitBody (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if v.testBit z.2.2 then [false,false]++Turing.MultiTapeTM.frame z.2.1++v.bits
  else [true,false]

def shortGraphBitQuery (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortGraphBitBody shortGraphBitQuery

lemma native_shortGraphBitBody : ComputableTidilyInPolyTime shortGraphBitBody
    (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hk := hi.snd'.snd'
  have hx := hi.snd'.fst'
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hv))
  exact ((native_binary_bit_read.comp (hv.prod hk)).cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortGraphBitBody;rfl)

lemma native_shortGraphBitQuery : ComputableTidilyInPolyTime shortGraphBitQuery encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := native_shortGraphBitBody.comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortGraphBitQuery;rfl)

lemma shortGraphBitQuery_code (F : Word → ℕ) (root w : Word) :
    taggedOracle (NaturalGraphLanguage F) (shortGraphBitQuery (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        (ofBits w).testBit k=true ∧ F x=ofBits w := by
  unfold shortGraphBitQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortGraphBitBody
    dsimp only
    by_cases hb : (ofBits w).testBit u.2=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bits {F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage F)) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound c d x.length) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists shortGraphBitQuery native_shortGraphBitQuery.computableInPolyTime
    (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortGraphBitQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hb := (hF x)
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (F x).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply hb.trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : F x < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (F x),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    simpa only [hv] using hbit

end APSCounting893.Main
end Component_90

section Component_91
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if B (z.2.1,(v,z.2.2)) then
    [false,false]++Turing.MultiTapeTM.frame (delta z.2.1)++v.bits
  else [true,false]

def shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool) (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortTransformBody shortTransformQuery

lemma native_shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformBody delta B)
      (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hx := hi.snd'.fst'
  have hk := hi.snd'.snd'
  have hb := hB.comp (hx.prod (hv.prod hk))
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (hd.comp hx)) (natBits.comp hv))
  exact (hb.cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortTransformBody;rfl)

lemma native_shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformQuery delta B) encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := (native_shortTransformBody delta B hd hB).comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortTransformQuery;rfl)

lemma shortTransformQuery_code (H : Word → ℕ) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool) (root w : Word) :
    taggedOracle (NaturalGraphLanguage H) (shortTransformQuery delta B (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        B (x,(ofBits w,k))=true ∧ H (delta x)=ofBits w := by
  unfold shortTransformQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortTransformBody
    dsimp only
    by_cases hb : B (u.1,(ofBits w,u.2))=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (c d : ℕ) (hH : ∀ x,(H (delta x)).bits.length ≤ polyBound c d x.length)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists (shortTransformQuery delta B)
    (native_shortTransformQuery delta B hd hB).computableInPolyTime (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortTransformQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (H (delta x)).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply (hH x).trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : H (delta x) < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (H (delta x)),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv,hbits] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    rw [←hv,hbits] at hbit
    exact hbit

end APSCounting893.Main
end Component_91

section Component_92
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma short_graph_native_domain_bounds (H : Word → ℕ) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    ∃ a b : ℕ,∀ x,(H (delta x)).bits.length ≤ polyBound a b x.length := by
  obtain ⟨c,d,hlen⟩ := hd.polyBounded_length.exists_le
  have hdelta : ∀ x,(delta x).length ≤ polyBound c d x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨e*(c+1)^f,d*f,?_⟩
  intro x
  apply (hH (delta x)).trans
  simp only [polyBound]
  have hb : (delta x).length+1 ≤ (c+1)*(x.length+1)^d := by
    have hp : 1 ≤ (x.length+1)^d := Nat.one_le_pow _ _ (by omega)
    have hh := hdelta x
    simp only [polyBound] at hh
    nlinarith
  have hp := Nat.pow_le_pow_left hb f
  rw [mul_pow,←pow_mul] at hp
  nlinarith

lemma AtCHLevel.short_graph_native_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H e f hH delta hd
  exact hG.short_graph_bit_transform delta B hd hB a b hbound hbits

end APSCounting893.Main
end Component_92

section Component_93
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma native_short_parameter_output_bounds {β : Type} {encB : β ↪ Word}
    (G : Word → ℕ) (c d : ℕ) (hG : ∀ x,(G x).bits.length ≤ polyBound c d x.length)
    (phi : Word × ℕ → β)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encB) :
    ∃ a b,∀ x,(encB (phi (x,G x))).length ≤ polyBound a b x.length := by
  obtain ⟨u,v,hlen⟩ := hphi.polyBounded_length.exists_le
  have hh : ∀ x,(encB (phi x)).length ≤ polyBound u v ((encPair encBits encNat x).length) := by
    simpa only [polyBound] using hlen
  refine ⟨u*(c+2)^v,(d+1)*v,?_⟩
  intro x
  let Z := (x.length+1)^(d+1)
  have hZ : x.length+1 ≤ Z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length+1) (by omega : 1 ≤ d+1)
  have hpow : (x.length+1)^d ≤ Z := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  have hGx : (G x).bits.length ≤ c*Z := (hG x).trans (Nat.mul_le_mul_left c hpow)
  have hin : (encPair encBits encNat (x,G x)).length+1 ≤ (c+2)*Z := by
    simp only [length_encPair,encBits_apply,encNat_apply]
    nlinarith
  apply (hh (x,G x)).trans
  have hpowin := Nat.pow_le_pow_left hin v
  simp only [mul_pow,←pow_mul] at hpowin
  simp only [polyBound]
  dsimp only [Z] at hpowin
  rw [←pow_mul] at hpowin
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left u hpowin

end APSCounting893.Main
end Component_93

section Component_94
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def implicitGateSource (child : Word × ℕ → Word) (z : Word) : Word :=
  let ctx := unframe z
  if ctx.headD false then ctx.tail else child (ctx.tail,ofBits (dropFrame z))
def implicitGateActive (N : Word → ℕ) (z : Word) : Bool :=
  let ctx := unframe z
  let i := ofBits (dropFrame z)
  if ctx.headD false then decide (i=0) else decide (i < N ctx.tail)
def implicitGateTerm (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (z : Word) : ℕ :=
  if implicitGateActive N z then F (implicitGateSource child z) else if one then 1 else 0

lemma native_implicitGateSource (child : Word × ℕ → Word)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (implicitGateSource child) encBits encBits := by
  have hctx := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hctx
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hctx
  exact (hm.cond ht (hc.comp (ht.prod hi))).of_enc_eq (fun z => by unfold implicitGateSource;rfl)
lemma native_implicitGateActive (N : Word → ℕ) (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitGateActive N) encBits encBool := by
  have hctx := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hctx
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hctx
  exact (hm.cond (decide_eq' hi (const 0)) (binary_lt' hi (hN.comp ht))).of_enc_eq
    (fun z => by unfold implicitGateActive;rfl)

def implicitGateBitQuery (N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (q : Word × ℕ) : Word :=
  if implicitGateActive N q.1 then
    [false,false]++naturalBitQuery (implicitGateSource child q.1) q.2
  else [true,(if one then (1 : ℕ) else 0).testBit q.2]

lemma native_implicitGateBitQuery (N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (implicitGateBitQuery N child one) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hsource := (native_implicitGateSource child hc).comp hi.fst'
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hsource) (native_graph_encodeNat.comp hi.snd'))
  have hunit := bitsCons (const true)
    (bitsCons (native_binary_bit_read.comp ((const (if one then (1 : ℕ) else 0)).prod hi.snd')) (const []))
  exact (((native_implicitGateActive N hN).comp hi.fst').cond hquery hunit).of_enc_eq (fun q => rfl)

lemma implicitGateBitQuery_correct (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (implicitGateBitQuery N child one (x,k)) ↔
      (implicitGateTerm F N child one x).testBit k=true := by
  unfold implicitGateBitQuery implicitGateTerm
  split_ifs <;> simp only [List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]

lemma AtCHLevel.implicit_gate_term_bits {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (implicitGateTerm F N child one)) :=
  hF.native_bit_oracle_transform (implicitGateBitQuery N child one) (native_implicitGateBitQuery N child one hN hc)
    (implicitGateBitQuery_correct F N child one)

lemma implicitGateTerm_carry (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (x i : Word) :
    implicitGateTerm F N child one (frame (true::x)++i)=if ofBits i=0 then F x else if one then 1 else 0 := by
  simp only [implicitGateTerm,implicitGateActive,implicitGateSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,ite_true,decide_eq_true_eq]
lemma implicitGateTerm_compute (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (x i : Word) :
    implicitGateTerm F N child one (frame (false::x)++i)=
      if ofBits i < N x then F (child (x,ofBits i)) else if one then 1 else 0 := by
  simp only [implicitGateTerm,implicitGateActive,implicitGateSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,decide_eq_true_eq]

lemma native_fanin_exponential_clock (N : Word → ℕ) (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ∃ a b,∀ x,N x ≤ 2^polyBound a b x.length := by
  obtain ⟨a,b,hlen⟩ := hN.polyBounded_length.exists_le
  refine ⟨a,b,?_⟩
  intro x
  exact (Nat.size_le.mp (by simpa only [encBits_apply,encNat_apply,polyBound,Nat.size_eq_bits_len] using hlen x)).le

end APSCounting893.Main
end Component_94

section Component_95
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma implicitGateTerm_exponential_height (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (c d : ℕ)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(implicitGateTerm F N child one x).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := (native_implicitGateSource child hc).polyBounded_length.exists_le
  have hs : ∀ x,(implicitGateSource child x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hsource : (implicitGateSource child x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hs x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (implicitGateSource child x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hsource d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  unfold implicitGateTerm
  split_ifs
  · exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
  · change 1 ≤ 2^polyBound (c*(u+1)^d) (v*d) x.length
    exact Nat.one_le_pow _ _ (by decide)
  · change 0 ≤ 2^polyBound (c*(u+1)^d) (v*d) x.length
    exact Nat.zero_le _

end APSCounting893.Main
end Component_95

section Component_96
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_96

section Component_97
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_rational_precomposition_height (rho : Word → RationalPair) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hHeight : ∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound c d x.length ∧
      (rho x).2.bits.length ≤ 2^polyBound c d x.length) :
    ∃ C E : ℕ,∀ x,(rho (source x)).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
      (rho (source x)).2.bits.length ≤ 2^polyBound C E x.length := by
  obtain ⟨u,v,hlen⟩:=hs.polyBounded_length.exists_le
  have hLen : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hSource : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh:=hLen x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hClock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh:=Nat.pow_le_pow_left hSource d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact ⟨(hHeight _).1.trans (Nat.pow_le_pow_right (by decide) hClock),
    (hHeight _).2.trans (Nat.pow_le_pow_right (by decide) hClock)⟩
end APSCounting893.Main
end Component_97

section Component_98
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma coefficientQueryTransform_polynomial_length :
    ∃ a b : ℕ,∀ w,(coefficientQueryTransform w).length ≤ polyBound a b (unframe w).length := by
  obtain ⟨u,v,hsize⟩:=native_kroneckerPackingCount.polyBounded_length.exists_le
  have hN : ∀ x,(kroneckerPackingCount x).bits.length ≤ polyBound u v x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hsize
  refine ⟨u+3,v+1,?_⟩
  intro w
  have hh:=(coefficientQueryTransform_length_bound w).trans (Nat.add_le_add_left (hN _) _)
  have hBase : (unframe w).length+1 ≤ ((unframe w).length+1)^(v+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ (unframe w).length+1) (by omega : 1 ≤ v+1)
  have hPow : ((unframe w).length+1)^v ≤ ((unframe w).length+1)^(v+1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ v)
  simp only [polyBound] at hh ⊢
  nlinarith [Nat.mul_le_mul_left u hPow]
lemma coefficientQuery_rational_height (rho : Word → RationalPair) (c d : ℕ)
    (hHeight : ∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound c d x.length ∧
      (rho x).2.bits.length ≤ 2^polyBound c d x.length) :
    ∃ C E : ℕ,∀ w,(rho (coefficientQueryTransform w)).1.natAbs.bits.length ≤
      2^polyBound C E (unframe w).length ∧
      (rho (coefficientQueryTransform w)).2.bits.length ≤ 2^polyBound C E (unframe w).length := by
  obtain ⟨u,v,hLen⟩:=coefficientQueryTransform_polynomial_length
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro w
  have hSource : (coefficientQueryTransform w).length+1 ≤ (u+1)*((unframe w).length+1)^v := by
    have hh:=hLen w
    have hp : 1 ≤ ((unframe w).length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hClock : polyBound c d (coefficientQueryTransform w).length ≤
      polyBound (c*(u+1)^d) (v*d) (unframe w).length := by
    have hh:=Nat.pow_le_pow_left hSource d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact ⟨(hHeight _).1.trans (Nat.pow_le_pow_right (by decide) hClock),
    (hHeight _).2.trans (Nat.pow_le_pow_right (by decide) hClock)⟩
end APSCounting893.Main
end Component_98

section Component_99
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
end Component_99

section Component_100

end Component_100

section Component_101

end Component_101

section Component_102

end Component_102

section Component_103
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma rationalInputBitQuery_injective (x i : Word) (part : CoefficientPart) (q : ℕ)
    (x' i' : Word) (part' : CoefficientPart) (q' : ℕ)
    (h : rationalInputBitQuery x i part q=rationalInputBitQuery x' i' part' q') :
    x=x' ∧ i=i' ∧ part=part' ∧ q=q' := by
  have hx := congrArg unframe h
  simp only [rationalInputBitQuery,List.append_assoc,unframe_frame_append] at hx
  subst x'
  have ht := congrArg dropFrame h
  simp only [rationalInputBitQuery,List.append_assoc,dropFrame_frame_append] at ht
  have hi := congrArg unframe ht
  simp only [unframe_frame_append] at hi
  subst i'
  have hp := congrArg dropFrame ht
  simp only [dropFrame_frame_append] at hp
  obtain ⟨he,hq⟩ := coefficientPart_append_injective part part' (encodeNat q) (encodeNat q') hp
  have hqq : q=q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl,rfl,he,hqq⟩

lemma rationalInputBitLanguage_query_iff (v : Word → Word → RationalPair) (x i : Word)
    (part : CoefficientPart) (q : ℕ) :
    RationalInputBitLanguage v (rationalInputBitQuery x i part q) ↔ representationBit (v x i) part q=true := by
  constructor
  · rintro ⟨x',i',part',q',he,hb⟩
    obtain ⟨hx,hi,hp,hq⟩ := rationalInputBitQuery_injective x i part q x' i' part' q' he
    subst x';subst i';subst part';subst q'
    exact hb
  · intro hb
    exact ⟨x,i,part,q,rfl,hb⟩
end APSCounting893.Main
end Component_103

section Component_104
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputPartCode (t : ℕ) : Word := if t=0 then [false,false] else if t=1 then [false,true] else [true]
def rationalOutputPart (z : Word) : ℕ :=
  let t := dropFrame z
  if t.headD false then 2 else if t.tail.headD false then 1 else 0
def rationalOutputRest (z : Word) : Word :=
  let t := dropFrame z
  if t.headD false then t.tail else t.tail.tail
def rationalOutputIndex (z : Word) : ℕ := ((decodeNat (rationalOutputRest z)).getD (0,[])).1

def rationalOutputCode (x : Word) (t q : ℕ) : Word := frame x++rationalOutputPartCode t++encodeNat q
def rationalOutputValid (z : Word) : Bool :=
  decide (z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z))

lemma rationalOutputPartCode_part (p : CoefficientPart) :
    rationalOutputPartCode (match p with | .sign=>0 | .numerator=>1 | .denominator=>2)=p.encode := by
  cases p <;> rfl
lemma rationalOutputPart_le (z : Word) : rationalOutputPart z ≤ 2 := by
  unfold rationalOutputPart
  dsimp only
  split_ifs <;> omega
lemma rationalOutput_parse_code (x : Word) (p : CoefficientPart) (q : ℕ) :
    unframe (rationalOutputBitQuery x p q)=x ∧
    rationalOutputPart (rationalOutputBitQuery x p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    rationalOutputIndex (rationalOutputBitQuery x p q)=q ∧
    rationalOutputValid (rationalOutputBitQuery x p q)=true := by
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa using decodeNat_code q []
  cases p <;> simp [rationalOutputBitQuery,rationalOutputPart,rationalOutputIndex,rationalOutputRest,
    rationalOutputValid,rationalOutputCode,rationalOutputPartCode,CoefficientPart.encode,List.append_assoc,
    unframe_frame_append,dropFrame_frame_append,hd]

lemma native_rationalOutputPartCode : ComputableTidilyInPolyTime rationalOutputPartCode encNat encBits :=
  ite_decide (decide_eq' (id' (encIn:=encNat)) (const 0)) (const [false,false])
    (ite_decide (decide_eq' (id' (encIn:=encNat)) (const 1)) (const [false,true]) (const [true]))
lemma native_rationalOutputPart : ComputableTidilyInPolyTime rationalOutputPart encBits encNat := by
  have ht := ComputableTidilyInPolyTime.dropFrame
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (const 2) ((hHead.comp (bitsTail.comp ht)).cond (const 1) (const 0))
lemma native_rationalOutputRest : ComputableTidilyInPolyTime rationalOutputRest encBits encBits := by
  have ht := ComputableTidilyInPolyTime.dropFrame
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (bitsTail.comp ht) (bitsTail.comp (bitsTail.comp ht))
lemma native_rationalOutputIndex : ComputableTidilyInPolyTime rationalOutputIndex encBits encNat := by
  have hq := native_decodeNat.comp native_rationalOutputRest
  have hget := optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>p.1)
    hq (const 0) (snd encBits (encPair encNat encBits)).fst'
  exact hget.of_enc_eq (fun z => by
    unfold rationalOutputIndex
    dsimp only [Function.comp_apply]
    cases decodeNat (rationalOutputRest z) <;> rfl)
lemma native_rationalOutputCode :
    ComputableTidilyInPolyTime (fun p : Word × (ℕ × ℕ)=>rationalOutputCode p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encNat encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  exact bitsAppend (bitsAppend ((bitsFrame encBits).comp hi.fst')
    (native_rationalOutputPartCode.comp hi.snd'.fst')) (native_graph_encodeNat.comp hi.snd'.snd')
lemma native_rationalOutputValid : ComputableTidilyInPolyTime rationalOutputValid encBits encBool :=
  decide_eq' (id' (encIn:=encBits)) (native_rationalOutputCode.comp
    (ComputableTidilyInPolyTime.unframe.prod (native_rationalOutputPart.prod native_rationalOutputIndex)))

lemma rationalOutputBitQuery_injective (x : Word) (p : CoefficientPart) (q : ℕ)
    (x' : Word) (p' : CoefficientPart) (q' : ℕ)
    (h : rationalOutputBitQuery x p q=rationalOutputBitQuery x' p' q') : x=x' ∧ p=p' ∧ q=q' := by
  have hx := congrArg unframe h
  simp only [rationalOutputBitQuery,List.append_assoc,unframe_frame_append] at hx
  subst x'
  have ht := congrArg dropFrame h
  simp only [rationalOutputBitQuery,List.append_assoc,dropFrame_frame_append] at ht
  obtain ⟨hp,hq⟩ := coefficientPart_append_injective p p' (encodeNat q) (encodeNat q') ht
  exact ⟨rfl,hp,(encodeNat_append_injective q q' [] [] (by simpa using hq)).1⟩
lemma rationalOutputBitLanguage_query_iff (v : Word → RationalPair) (x : Word) (p : CoefficientPart) (q : ℕ) :
    RationalOutputBitLanguage v (rationalOutputBitQuery x p q) ↔ representationBit (v x) p q=true := by
  constructor
  · rintro ⟨x',p',q',he,hb⟩
    obtain ⟨hx,hp,hq⟩ := rationalOutputBitQuery_injective x p q x' p' q' he
    subst x';subst p';subst q'
    exact hb
  · exact fun h => ⟨x,p,q,rfl,h⟩
end APSCounting893.Main
end Component_104

section Component_105
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputMap (u : Word → Word) (z : Word) : Word :=
  if rationalOutputValid z then
    rationalOutputCode (u (unframe z)) (rationalOutputPart z) (rationalOutputIndex z) else []
lemma native_rationalOutputMap (u : Word → Word) (hu : ComputableTidilyInPolyTime u encBits encBits) :
    ComputableTidilyInPolyTime (rationalOutputMap u) encBits encBits :=
  native_rationalOutputValid.cond (native_rationalOutputCode.comp
    ((hu.comp ComputableTidilyInPolyTime.unframe).prod (native_rationalOutputPart.prod native_rationalOutputIndex))) (const [])
lemma rationalOutputMap_code (u : Word → Word) (x : Word) (p : CoefficientPart) (q : ℕ) :
    rationalOutputMap u (rationalOutputBitQuery x p q)=rationalOutputBitQuery (u x) p q := by
  obtain ⟨hx,hp,hq,hv⟩ := rationalOutput_parse_code x p q
  simp only [rationalOutputMap,hv,ite_true,hx,hp,hq,rationalOutputCode]
  cases p <;> rfl
lemma rationalOutput_empty (v : Word → RationalPair) : ¬RationalOutputBitLanguage v [] := by
  rintro ⟨x,p,q,he,hb⟩
  have hlen := congrArg List.length he
  cases p <;> simp [rationalOutputBitQuery,CoefficientPart.encode,List.length_append] at hlen
lemma rationalOutputMap_correct (u : Word → Word) (v : Word → RationalPair) (z : Word) :
    RationalOutputBitLanguage v (rationalOutputMap u z) ↔ RationalOutputBitLanguage (v ∘ u) z := by
  by_cases hv : rationalOutputValid z=true
  · have he : z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z) := of_decide_eq_true hv
    have ht := rationalOutputPart_le z
    obtain h0|h1|h2 : rationalOutputPart z=0 ∨ rationalOutputPart z=1 ∨ rationalOutputPart z=2 := by omega
    all_goals
      have hh : ∃ p : CoefficientPart,z=rationalOutputBitQuery (unframe z) p (rationalOutputIndex z) := by
        first
        | exact ⟨.sign,by simpa [rationalOutputCode,h0,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.numerator,by simpa [rationalOutputCode,h1,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.denominator,by simpa [rationalOutputCode,h2,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
      obtain ⟨p,hp⟩ := hh
      rw [hp,rationalOutputMap_code,rationalOutputBitLanguage_query_iff,rationalOutputBitLanguage_query_iff]
      rfl
  · have hFalse : ¬RationalOutputBitLanguage (v ∘ u) z := by
      rintro ⟨x,p,q,he,hb⟩
      exact hv (he ▸ (rationalOutput_parse_code x p q).2.2.2)
    simp only [rationalOutputMap,Bool.eq_false_iff.mpr hv,Bool.false_eq_true,ite_false,hFalse,iff_false]
    exact rationalOutput_empty v
lemma AtCHLevel.rational_output_preimage {v : Word → RationalPair} {j : ℕ}
    (hV : AtCHLevel j (RationalOutputBitLanguage v)) (u : Word → Word)
    (hu : ComputableTidilyInPolyTime u encBits encBits) :
    AtCHLevel (j+2) (RationalOutputBitLanguage (v ∘ u)) := by
  have hh := hV.native_tagged_preimage (fun z => [false,false]++rationalOutputMap u z)
    (bitsAppend (const [false,false]) (native_rationalOutputMap u hu)).computableInPolyTime
  convert hh using 1
  funext z
  simpa only [List.cons_append,List.nil_append,taggedOracle] using
    propext (rationalOutputMap_correct u v z).symm
end APSCounting893.Main
end Component_105

section Component_106
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_division_free_circuit_coefficient_access_proof :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 18763 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E (unframe x).length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E (unframe x).length) ∧
      ∀ (n : ℕ) (A : ArithmeticCircuit n) (o : Fin A.outputs.length) (e : Fin n →₀ ℕ),
        ValidCircuit .rational A →
        (∀ g ∈ A.gates,match g with | .div _ _=>False | _=>True) →
        n ≤ (A.encode++(A.outputs[o]).bits).length →
        (rho (frame (A.encode++(A.outputs[o]).bits)++encodeList encodeNat (List.ofFn (fun i=>e i)))).value=
          (circuitPolynomials .rational A o).coeff e := by
  obtain ⟨sigma,c,d,hBits,hPos,hHeight,hValue⟩:=decoded_univariate_coefficient_representation
  obtain ⟨C,E,hHeight'⟩:=coefficientQuery_rational_height sigma c d hHeight
  refine ⟨sigma ∘ coefficientQueryTransform,C,E,
    hBits.rational_output_preimage coefficientQueryTransform native_coefficientQueryTransform,
    fun x=>hPos _,hHeight',?_⟩
  intro n A o e hValid hDivFree hn
  dsimp only [Function.comp_apply]
  rw [coefficientQueryTransform_typed A o hn e]
  exact typedCoefficientRecovery sigma hValue A hValid hDivFree o hn e
end APSCounting893.Main
end Component_106

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 18763 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E (unframe x).length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E (unframe x).length) ∧
      ∀ (n : ℕ) (A : ArithmeticCircuit n) (o : Fin A.outputs.length) (e : Fin n →₀ ℕ),
        ValidCircuit .rational A →
        (∀ g ∈ A.gates,match g with | .div _ _=>False | _=>True) →
        n ≤ (A.encode++(A.outputs[o]).bits).length →
        (rho (frame (A.encode++(A.outputs[o]).bits)++encodeList encodeNat (List.ofFn (fun i=>e i)))).value=
          (circuitPolynomials .rational A o).coeff e := by
  exact uniform_division_free_circuit_coefficient_access_proof
