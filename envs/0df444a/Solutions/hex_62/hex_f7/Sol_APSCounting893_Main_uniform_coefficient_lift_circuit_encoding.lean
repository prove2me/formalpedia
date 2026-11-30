-- Prove2me | solution 1 for APSCounting893.Main.uniform_coefficient_lift_circuit_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:40:53.400152+00:00
-- url     : https://prove2.me/submissions/2136af78-5f7b-4e3d-95ca-95cd93b17f47

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_cc.hex_3f.Thm_APSCounting893_Main_bounded_modular_dimension_certificates
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_13.hex_48.Thm_APSCounting893_Main_native_positive_coprime_in_ch
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_14.hex_f2.Thm_APSCounting893_Main_uniform_circuit_composition_encoding
import Theorems.hex_0d.hex_75.Thm_APSCounting893_Main_uniform_constant_parameter_circuit_encoding
import Theorems.hex_98.hex_79.Thm_APSCounting893_Main_uniform_sparse_circuit_encoding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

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
      by_cases h : w.idxOf false<w.length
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
end Component_0

section Component_1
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
  if p.1≤p.2.length then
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
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_11

section Component_12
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
end Component_12

section Component_13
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
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decodeRawConstant_empty (rest : Word) :
    decodeRawConstant (encodeList encodeRat [] ++ rest) =
      some (rawConstant ((false,0),1),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,decodeNat_code,decodeRawConstantBody]

lemma decodeRawConstant_singleton (q : ℚ) (rest : Word) :
    decodeRawConstant (encodeList encodeRat [q] ++ rest) =
      some (rawConstant ((decide (q.num<0),q.num.natAbs),q.den),rest) := by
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
end Component_14

section Component_15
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
end Component_15

section Component_16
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
end Component_16

section Component_17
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

def encodeRawSigned (z : Bool × ℕ) : Word := z.1::encodeNat z.2

lemma native_encodeRawSigned : ComputableTidilyInPolyTime encodeRawSigned
    (encPair encBool encNat) encBits := by
  have hi := id' (encIn:=encPair encBool encNat)
  exact bitsCons hi.fst' (native_encodeNat.comp hi.snd')

def encodeRawAssignment (a : RawAssignment) : Word :=
  encodeList (fun e => encodeNat e.1++encodeRawSigned e.2) a

lemma native_encodeRawAssignment : ComputableTidilyInPolyTime encodeRawAssignment
    encRawAssignment encBits := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  exact native_encodeList _ _ (bitsAppend (native_encodeNat.comp hi.fst')
    (native_encodeRawSigned.comp hi.snd'))

lemma decodeSignedNat_raw_code (z : Bool × ℕ) (rest : Word) :
    decodeSignedNat (encodeRawSigned z++rest)=some (z,rest) := by
  rcases z with ⟨b,a⟩
  simp [decodeSignedNat,encodeRawSigned,decodeNat_code]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawSignedInteger (r : Bool × ℕ) : ℤ:=if r.1 then -(r.2 : ℤ) else (r.2 : ℤ)
def rawSignedCanonical (r : Bool × ℕ) : Prop:=r.1=true → r.2≠0
def rawRationalCanonical (r : RawRational) : Prop:=
  0<r.2 ∧ Nat.Coprime r.1.2 r.2 ∧ rawSignedCanonical r.1
lemma raw_signed_integer_natAbs (r : Bool × ℕ) : (rawSignedInteger r).natAbs=r.2:=by
  rcases r with ⟨b,a⟩
  cases b <;> simp [rawSignedInteger]
lemma raw_signed_integer_sign (r : Bool × ℕ) (h : rawSignedCanonical r) :
    decide (rawSignedInteger r<0)=r.1 := by
  rcases r with ⟨b,a⟩
  cases b
  · simp [rawSignedInteger]
  · have ha : a≠0:=h rfl
    change decide (-(a : ℤ)<0)=true
    exact decide_eq_true (neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ha))
lemma raw_signed_integer_encode (r : Bool × ℕ) (h : rawSignedCanonical r) :
    encodeInt (rawSignedInteger r)=encodeRawSigned r := by
  simp only [encodeInt,encodeRawSigned,raw_signed_integer_natAbs,raw_signed_integer_sign r h]
lemma raw_signed_data_canonical (z : ℤ) : rawSignedCanonical (decide (z<0),z.natAbs) := by
  intro hz
  have hNeg : z<0:=of_decide_eq_true hz
  exact Int.natAbs_ne_zero.mpr hNeg.ne
lemma raw_rational_data_canonical (q : ℚ) :
    rawRationalCanonical ((decide (q.num<0),q.num.natAbs),q.den):=
  ⟨q.den_pos,q.reduced,raw_signed_data_canonical q.num⟩
def canonicalRawRationalValue (r : RawRational) (h : rawRationalCanonical r) : ℚ:=
  Rat.mk' (rawSignedInteger r.1) r.2 h.1.ne' (by rw [raw_signed_integer_natAbs];exact h.2.1)
lemma canonical_raw_rational_value_code (r : RawRational) (h : rawRationalCanonical r) :
    encodeRat (canonicalRawRationalValue r h)=encodeRawSigned r.1++encodeNat r.2 := by
  change encodeInt (rawSignedInteger r.1)++encodeNat r.2=_
  rw [raw_signed_integer_encode r.1 h.2.2]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev FullRawGate:=ℕ × (ℕ × (ℕ × List RawRational))
def encFullRawRational : RawRational ↪ Word:=encPair (encPair encBool encNat) encNat
def encFullRawGate : FullRawGate ↪ Word:=
  encPair encNat (encPair encNat (encPair encNat (encList encFullRawRational)))
def fullRawVariable (i : ℕ) : FullRawGate:=(0,(i,(0,[])))
def fullRawConstant (cs : List RawRational) : FullRawGate:=(1,(0,(0,cs)))
def fullRawOperation (tag : ℕ) (ab : ℕ × ℕ) : FullRawGate:=(tag,(ab.1,(ab.2,[])))
def fullRawRationalWord (r : RawRational) : Word:=encodeRawSigned r.1++encodeNat r.2
def fullRawGateWord (g : FullRawGate) : Word:=
  encodeNat g.1++if g.1=0 then encodeNat g.2.1 else
    if g.1=1 then encodeList fullRawRationalWord g.2.2.2 else encodeNat g.2.1++encodeNat g.2.2.1
abbrev FullRawCircuit:=ℕ × (List FullRawGate × List ℕ)
def encFullRawCircuit : FullRawCircuit ↪ Word:=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
def fullRawCircuitWord (C : FullRawCircuit) : Word:=
  encodeNat C.1++encodeList fullRawGateWord C.2.1++encodeList encodeNat C.2.2
abbrev FullRawSample:=FullRawCircuit × List (Bool × ℕ)
def encFullRawSample : FullRawSample ↪ Word:=encPair encFullRawCircuit (encList (encPair encBool encNat))
def fullRawSampleWord (s : FullRawSample) : Word:=
  fullRawCircuitWord s.1++encodeList encodeRawSigned s.2

def decodeFullRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤4 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeFullRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeFullRawGateBody (tag,w))
def decodeFullRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeFullRawGate) (decoderList decodeNat))
def decodeFullRawSample : Word → Option (FullRawSample × Word):=
  decoderPair decodeFullRawCircuit (decoderList decodeSignedNat)
def fullRawSampleData (w : Word) : FullRawSample:=
  ((decodeFullRawSample w).getD (((0,([],[])),[]),[])).1
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_rational_word :
    ComputableTidilyInPolyTime fullRawRationalWord encFullRawRational encBits:=by
  have hi:=id' (encIn:=encFullRawRational)
  exact bitsAppend (native_encodeRawSigned.comp hi.fst') (native_encodeNat.comp hi.snd')
lemma native_full_raw_gate_word :
    ComputableTidilyInPolyTime fullRawGateWord encFullRawGate encBits:=by
  have hi:=id' (encIn:=encFullRawGate)
  have hTag:=hi.fst'
  have hA:=native_encodeNat.comp hi.snd'.fst'
  have hB:=native_encodeNat.comp hi.snd'.snd'.fst'
  have hCS:=(native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.snd'.snd'.snd'
  exact bitsAppend (native_encodeNat.comp hTag)
    (ite_decide (decide_eq' hTag (const 0)) hA
      (ite_decide (decide_eq' hTag (const 1)) hCS (bitsAppend hA hB)))
lemma native_full_raw_circuit_word :
    ComputableTidilyInPolyTime fullRawCircuitWord encFullRawCircuit encBits:=by
  have hi:=id' (encIn:=encFullRawCircuit)
  exact bitsAppend (bitsAppend (native_encodeNat.comp hi.fst')
    ((native_encodeList encFullRawGate fullRawGateWord native_full_raw_gate_word).comp hi.snd'.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd'.snd')
lemma native_full_raw_sample_word :
    ComputableTidilyInPolyTime fullRawSampleWord encFullRawSample encBits:=by
  have hi:=id' (encIn:=encFullRawSample)
  exact bitsAppend (native_full_raw_circuit_word.comp hi.fst')
    ((native_encodeList (encPair encBool encNat) encodeRawSigned native_encodeRawSigned).comp hi.snd')
lemma native_full_raw_variable :
    ComputableTidilyInPolyTime fullRawVariable encNat encFullRawGate:=
  (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const ([] : List RawRational))))
lemma native_full_raw_constant :
    ComputableTidilyInPolyTime fullRawConstant (encList encFullRawRational) encFullRawGate:=
  (const 1).prod ((const 0).prod ((const 0).prod (id' (encIn:=encList encFullRawRational))))
lemma native_full_raw_operation :
    ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ)=>fullRawOperation p.1 p.2)
      (encPair encNat (encPair encNat encNat)) encFullRawGate:=by
  have hi:=id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const ([] : List RawRational))))
lemma native_decode_full_raw_gate_body :
    ComputableTidilyInPolyTime decodeFullRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 4)) hOperation (const none)))
lemma native_decode_full_raw_gate :
    ComputableTidilyInPolyTime decodeFullRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_full_raw_gate_body
lemma native_decode_full_raw_circuit :
    ComputableTidilyInPolyTime decodeFullRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeFullRawGate native_decode_full_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
lemma native_decode_full_raw_sample :
    ComputableTidilyInPolyTime decodeFullRawSample encBits (encOption (encPair encFullRawSample encBits)):=
  native_decoderPair encFullRawCircuit (encList (encPair encBool encNat)) _ _ native_decode_full_raw_circuit
    (native_decoderList (encPair encBool encNat) decodeSignedNat native_decodeSignedNat)
lemma native_full_raw_sample_data : ComputableTidilyInPolyTime fullRawSampleData encBits encFullRawSample:=
  (optionGetDWithInput native_decode_full_raw_sample (const (((0,([],[])),[]),[]))).fst'
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationRest (w : Word) : Word :=
  if w.headD false then
    let characteristic := (decodeNat (w.drop 1)).getD (0,[])
    ((decoderList decodeNat characteristic.2).getD ([],[])).2
  else if (w.drop 1).headD false then
    ((decoderList decodeRawRational (w.drop 2)).getD ([],[])).2
  else w.drop 2
lemma native_coefficient_presentation_rest :
    ComputableTidilyInPolyTime coefficientPresentationRest encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hDrop1 := bitsDropWithInput hi (const (1 : ℕ))
  have hDrop2 := bitsDropWithInput hi (const (2 : ℕ))
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have hCharacteristic := optionGetDWithInput (native_decodeNat.comp hDrop1) (const (0,[]))
  have hNatList := native_decoderList encNat decodeNat native_decodeNat
  have hFinite := (optionGetDWithInput (hNatList.comp hCharacteristic.snd') (const ([],[]))).snd'
  have hRatList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  have hNumber := (optionGetDWithInput (hRatList.comp hDrop2) (const ([],[]))).snd'
  have h := hHead.cond hFinite ((hHead.comp hDrop1).cond hNumber hDrop2)
  exact h
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseTerm := List RawRational × List ℕ
abbrev RawSparseSystem := List (List RawSparseTerm)
def encRawSparseTerm : RawSparseTerm ↪ Word :=
  encPair (encList encFullRawRational) (encList encNat)
def encRawSparseSystem : RawSparseSystem ↪ Word := encList (encList encRawSparseTerm)
def decodeRawSparseTerm : Word → Option (RawSparseTerm × Word) :=
  decoderPair (decoderList decodeRawRational) (decoderList decodeNat)
def decodeRawSparseSystem : Word → Option ((ℕ × RawSparseSystem) × Word) :=
  decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
lemma native_decode_raw_sparse_term :
    ComputableTidilyInPolyTime decodeRawSparseTerm encBits
      (encOption (encPair encRawSparseTerm encBits)) :=
  native_decoderPair (encList encFullRawRational) (encList encNat) _ _
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    (native_decoderList encNat decodeNat native_decodeNat)
lemma native_decode_raw_sparse_system :
    ComputableTidilyInPolyTime decodeRawSparseSystem encBits
      (encOption (encPair (encPair encNat encRawSparseSystem) encBits)) :=
  native_decoderPair encNat encRawSparseSystem _ _ native_decodeNat
    (native_decoderList (encList encRawSparseTerm) _
      (native_decoderList encRawSparseTerm decodeRawSparseTerm native_decode_raw_sparse_term))
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawAffineBasis (r i : ℕ) : List ℕ :=
  (List.range r).map (fun j => if j=i then 1 else 0)
def rawAffineLinearTerm (r : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawAffineBasis r p.2)
def rawAffineRow (r : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  ([cs.headD ((false,0),1)],List.replicate r 0)::
    cs.tail.zipIdx.map (rawAffineLinearTerm r)
def rawAffineSparseSystem (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  x.2.map (rawAffineRow x.1)
def encRawAffineSparseInput : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
def rawSparseTermWord (t : RawSparseTerm) : Word :=
  encodeList fullRawRationalWord t.1++encodeList encodeNat t.2
def rawAffineSparseWord (x : ℕ × List (List RawRational)) : Word :=
  encodeNat x.1++encodeList (encodeList rawSparseTermWord) (rawAffineSparseSystem x)
lemma native_raw_affine_basis :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ => rawAffineBasis x.1 x.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => if p.2=p.1 then 1 else 0)
      (encPair encUnary encUnary) encNat :=
    ite_decide (decide_eq' (snd encUnary encUnary) (fst encUnary encUnary)) (const 1) (const 0)
  exact mapWith hTest hi.snd' (range.comp hi.fst')
lemma native_raw_affine_linear_term :
    ComputableTidilyInPolyTime (fun x : ℕ × (RawRational × ℕ) => rawAffineLinearTerm x.1 x.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_affine_basis.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_affine_row :
    ComputableTidilyInPolyTime (fun x : ℕ × List RawRational => rawAffineRow x.1 x.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  have hHead := (headD (encA := encFullRawRational) (encL := encList encFullRawRational)
    (((false,0),1) : RawRational)).comp hi.snd'
  have hTail := (tail (encA := encFullRawRational) (encL := encList encFullRawRational)).comp hi.snd'
  have hZip := (zipIdx encFullRawRational).comp hTail
  have hTerms := mapWith native_raw_affine_linear_term hi.fst' hZip
  have hZeros := replicate hi.fst' (const (encMid := encNat) (0 : ℕ))
  exact cons' ((cons' hHead (const [])).prod hZeros) hTerms
lemma native_raw_affine_sparse_system :
    ComputableTidilyInPolyTime rawAffineSparseSystem encRawAffineSparseInput encRawSparseSystem := by
  have hi := id' (encIn := encRawAffineSparseInput)
  exact mapWith native_raw_affine_row hi.fst' hi.snd'
lemma native_raw_sparse_term_word :
    ComputableTidilyInPolyTime rawSparseTermWord encRawSparseTerm encBits := by
  have hi := id' (encIn := encRawSparseTerm)
  exact bitsAppend
    ((native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.fst')
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd')
lemma native_raw_affine_sparse_word :
    ComputableTidilyInPolyTime rawAffineSparseWord encRawAffineSparseInput encBits := by
  have hArity := unary_to_binary.comp (fst encUnary (encList (encList encFullRawRational)))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hArity) (hSystem.comp native_raw_affine_sparse_system)
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawPowerBasisExponents (n k : ℕ) : List ℕ :=
  (List.range (n+1)).map (fun i => if i=n then k else 0)
def rawPowerBasisTerm (n : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawPowerBasisExponents n p.2)
def rawPowerBasisSparse (n : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  cs.zipIdx.map (rawPowerBasisTerm n)
def rawCoefficientParameterSparse (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  (List.range x.1).map (fun i =>
    [rawAffineLinearTerm (x.1+1) (((false,1),1),i)])++
    (x.2++[[]]).map (rawPowerBasisSparse x.1)
def encRawCoefficientParameters : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
lemma native_raw_power_basis_exponents :
    ComputableTidilyInPolyTime (fun p : ℕ × ℕ => rawPowerBasisExponents p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => if p.2=p.1.1 then p.1.2 else 0)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ite_decide
      (decide_eq' (snd (encPair encUnary encUnary) encUnary)
        (fst encUnary encUnary |>.comp (fst (encPair encUnary encUnary) encUnary)))
      (unary_to_binary.comp (snd encUnary encUnary |>.comp (fst (encPair encUnary encUnary) encUnary)))
      (const 0)
  have hRange := range.comp (unary_add.comp (hi.fst'.prod (const (1 : ℕ))))
  exact mapWith hTest hi hRange
lemma native_raw_power_basis_term :
    ComputableTidilyInPolyTime
      (fun p : ℕ × (RawRational × ℕ) => rawPowerBasisTerm p.1 p.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_power_basis_exponents.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_power_basis_sparse :
    ComputableTidilyInPolyTime (fun p : ℕ × List RawRational => rawPowerBasisSparse p.1 p.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  exact mapWith native_raw_power_basis_term hi.fst'
    ((zipIdx encFullRawRational).comp hi.snd')
lemma native_raw_coefficient_parameter_sparse :
    ComputableTidilyInPolyTime rawCoefficientParameterSparse encRawCoefficientParameters encRawSparseSystem := by
  have hi := id' (encIn := encRawCoefficientParameters)
  have hN := hi.fst'
  have hSucc := unary_add.comp (hN.prod (const (1 : ℕ)))
  have hOld : ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ => [rawAffineLinearTerm p.1 (((false,1),1),p.2)])
      (encPair encUnary encUnary) (encList encRawSparseTerm) := by
    have hj := id' (encIn := encPair encUnary encUnary)
    have hOne : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => (((false,1),1) : RawRational))
        (encPair encUnary encUnary) encFullRawRational := const _
    have hTerm := native_raw_affine_linear_term.comp (hj.fst'.prod (hOne.prod hj.snd'))
    exact cons' hTerm (const [])
  have hInputs := mapWith hOld hSucc (range.comp hN)
  have hLabels := listAppend' hi.snd' (const [[]])
  have hParameters := mapWith native_raw_power_basis_sparse hN hLabels
  exact listAppend' hInputs hParameters
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
def rationalEncodingData (q : ℚ) : RawRational:=((decide (q.num < 0),q.num.natAbs),q.den)
def ArithmeticGate.fullRaw {n : ℕ} : ArithmeticGate n → FullRawGate
  | .variable i=>fullRawVariable i.val
  | .constant cs=>fullRawConstant (cs.map rationalEncodingData)
  | .add a b=>fullRawOperation 2 (a,b)
  | .sub a b=>fullRawOperation 3 (a,b)
  | .mul a b=>fullRawOperation 4 (a,b)
  | .div a b=>fullRawOperation 5 (a,b)
def ArithmeticCircuit.fullRaw {n : ℕ} (C : ArithmeticCircuit n) : FullRawCircuit:=
  (n,(C.gates.map ArithmeticGate.fullRaw,C.outputs))
lemma full_raw_gate_word_typed {n : ℕ} (g : ArithmeticGate n) :
    fullRawGateWord g.fullRaw=g.encode := by
  cases g <;> simp [ArithmeticGate.fullRaw,fullRawGateWord,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.encode,encodeList,List.flatMap_map,Function.comp_def,
    fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
  rename_i cs
  apply congrArg (fun f : ℚ → Word=>cs.flatMap f)
  funext q
  simp [encodeRat,encodeInt]
lemma full_raw_circuit_word_typed {n : ℕ} (C : ArithmeticCircuit n) :
    fullRawCircuitWord C.fullRaw=C.encode := by
  have hFunction : (fun g : ArithmeticGate n=>fullRawGateWord g.fullRaw)=ArithmeticGate.encode:=
    funext full_raw_gate_word_typed
  simp only [fullRawCircuitWord,ArithmeticCircuit.fullRaw,ArithmeticCircuit.encode,encodeList,
    List.length_map,List.flatMap_map,hFunction]
lemma decode_full_raw_gate_code {n : ℕ} (g : ArithmeticGate n) (hNoDiv : circuitGateNoDivision g)
    (rest : Word) :
    decodeFullRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderWith,decoderPair]
  | div a b => cases hNoDiv
lemma decode_full_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (rest : Word) :
    decodeFullRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeFullRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeFullRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_full_raw_gate_code g (hNoDiv g hg) tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeFullRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeFullRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decode_nat_list_code (xs : List ℕ) (rest : Word) :
    decoderList decodeNat (encodeList encodeNat xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code decodeNat encodeNat id xs
    (fun a _ tail => decodeNat_code a tail) (fun a _ => by simp [encodeNat]) rest
  simpa only [List.map_id] using h
lemma decode_full_rational_list_code (xs : List ℚ) (rest : Word) :
    decoderList decodeRawRational (encodeList encodeRat xs++rest)=
      some (xs.map rationalEncodingData,rest) := by
  apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData xs
  · intro q _ tail
    exact decodeRawRational_encodeRat q tail
  · intro q _
    have hn : 0 < (encodeNat q.den).length := by simp [encodeNat]
    simp only [encodeRat,List.length_append]
    omega
lemma coefficient_presentation_rest_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationRest (P.encode++rest)=rest := by
  cases P with
  | rational =>
    simp [CoefficientPresentation.encode,coefficientPresentationRest]
  | number f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,Bool.false_eq_true,if_false,List.drop_succ_cons,
      List.drop_zero,if_true,List.append_assoc]
    rw [decode_full_rational_list_code]
    rfl
  | finite p hp f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,if_true,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
    rfl
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def sparseTermWord {n : ℕ} (t : SparseTerm n) : Word :=
  encodeList encodeRat t.coefficient++encodeList encodeNat (List.ofFn t.exponent)
def rawSparseTermOfTyped {n : ℕ} (t : SparseTerm n) : RawSparseTerm :=
  (t.coefficient.map rationalEncodingData,List.ofFn t.exponent)
def rawSparseSystemOfTyped {n : ℕ} (S : SparseSystem n) : RawSparseSystem :=
  S.map (List.map rawSparseTermOfTyped)
lemma encode_list_length_pos {α : Type} (f : α → Word) (xs : List α) :
    0 < (encodeList f xs).length := by
  have h : 0 < (encodeNat xs.length).length := by simp [encodeNat]
  simp only [encodeList,List.length_append]
  omega
lemma decode_raw_sparse_term_code {n : ℕ} (t : SparseTerm n) (rest : Word) :
    decodeRawSparseTerm (sparseTermWord t++rest)=some (rawSparseTermOfTyped t,rest) := by
  simp only [decodeRawSparseTerm,sparseTermWord,decoderPair,decoderBind,List.append_assoc,
    decode_full_rational_list_code,Option.elim_some,decode_nat_list_code]
  rfl
lemma decode_raw_sparse_output_code {n : ℕ} (terms : List (SparseTerm n)) (rest : Word) :
    decoderList decodeRawSparseTerm (encodeList sparseTermWord terms++rest)=
      some (terms.map rawSparseTermOfTyped,rest) := by
  apply decoderList_mapped_code decodeRawSparseTerm sparseTermWord rawSparseTermOfTyped terms
  · intro t _ tail
    exact decode_raw_sparse_term_code t tail
  · intro t _
    have h := encode_list_length_pos encodeRat t.coefficient
    simp only [sparseTermWord,List.length_append]
    omega
lemma decode_raw_sparse_system_code {n : ℕ} (S : SparseSystem n) (rest : Word) :
    decodeRawSparseSystem (encodeSparse S++rest)=some ((n,rawSparseSystemOfTyped S),rest) := by
  have hAll : decoderList (decoderList decodeRawSparseTerm)
      (encodeList (encodeList sparseTermWord) S++rest)=some (rawSparseSystemOfTyped S,rest) := by
    apply decoderList_mapped_code _ (encodeList sparseTermWord) (List.map rawSparseTermOfTyped) S
    · intro terms _ tail
      exact decode_raw_sparse_output_code terms tail
    · intro terms _
      exact encode_list_length_pos _ _
  change decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
    ((encodeNat n++encodeList (encodeList sparseTermWord) S)++rest)=_
  simp only [decoderPair,decoderBind,List.append_assoc,decodeNat_code,Option.elim_some]
  rw [hAll]
  rfl
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma zip_idx_of_fn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx=List.ofFn (fun i : Fin n => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp
lemma raw_affine_basis_typed {r : ℕ} (i : Fin r) :
    rawAffineBasis r i.val=List.ofFn (fun k : Fin r => if k=i then 1 else 0) := by
  apply List.ext_getElem
  · simp [rawAffineBasis]
  · intro k hk hk'
    simp [rawAffineBasis,Fin.ext_iff]
lemma raw_affine_linear_term_typed {r : ℕ} (a : ℚ) (i : Fin r) :
    rawAffineLinearTerm r (rationalEncodingData a,i.val)=
      rawSparseTermOfTyped
        ({coefficient := [a],exponent := fun k : Fin r => if k=i then 1 else 0} : SparseTerm r) := by
  simp only [rawAffineLinearTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_affine_basis_typed]
lemma raw_affine_row_typed {r : ℕ} (a : Fin r → ℚ) (b : ℚ) :
    rawAffineRow r (rationalEncodingData b::List.ofFn (fun i => rationalEncodingData (a i)))=
      (({coefficient := [b],exponent := fun _ => 0} : SparseTerm r)::
        List.ofFn (fun i : Fin r =>
          ({coefficient := [a i],exponent := fun k => if k=i then 1 else 0} : SparseTerm r))).map
            rawSparseTermOfTyped := by
  simp only [rawAffineRow,List.headD_cons,List.tail_cons,zip_idx_of_fn,List.map_cons,
    List.map_ofFn,Function.comp_def,raw_affine_linear_term_typed,rawSparseTermOfTyped,
    List.map_nil,List.ofFn_const]
lemma raw_affine_sparse_system_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseSystem (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      rawSparseSystemOfTyped (rationalAffineSparse a b) := by
  simp only [rawAffineSparseSystem,rawSparseSystemOfTyped,rationalAffineSparse,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact raw_affine_row_typed (fun i => a (j,i)) (b j)
lemma full_raw_rational_word_typed (q : ℚ) :
    fullRawRationalWord (rationalEncodingData q)=encodeRat q := by
  simp [fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
lemma raw_sparse_term_word_typed {n : ℕ} (t : SparseTerm n) :
    rawSparseTermWord (rawSparseTermOfTyped t)=sparseTermWord t := by
  simp only [rawSparseTermWord,rawSparseTermOfTyped,sparseTermWord,encodeList,
    List.length_map,List.flatMap_map,Function.comp_def,full_raw_rational_word_typed]
lemma raw_affine_sparse_word_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseWord (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      encodeSparse (rationalAffineSparse a b) := by
  unfold rawAffineSparseWord
  rw [raw_affine_sparse_system_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,
    List.flatMap_map,Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_power_basis_exponents_typed (n k : ℕ) :
    rawPowerBasisExponents n k=List.ofFn
      (fun i : Fin (n+1) => if i=Fin.last n then k else 0) := by
  apply List.ext_getElem
  · simp [rawPowerBasisExponents]
  · intro i hi hi'
    simp only [rawPowerBasisExponents,List.getElem_map,List.getElem_range,List.getElem_ofFn,
      Fin.ext_iff,Fin.val_last,Fin.val_mk]
lemma raw_power_basis_sparse_typed (n : ℕ) (cs : List ℚ) :
    rawPowerBasisSparse n (cs.map rationalEncodingData)=
      (powerBasisSparse cs (Fin.last n)).map rawSparseTermOfTyped := by
  have hCs : cs.map rationalEncodingData=List.ofFn
      (fun k : Fin cs.length => rationalEncodingData cs[k]) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_ofFn,Fin.getElem_fin]
  rw [hCs]
  simp only [rawPowerBasisSparse,zip_idx_of_fn,List.map_ofFn,powerBasisSparse,Function.comp_def]
  apply congrArg List.ofFn
  funext k
  simp only [rawPowerBasisTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_power_basis_exponents_typed]
lemma range_map_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp
lemma labels_with_default_ofFn (labels : List (List ℚ)) :
    labels++[[]]=List.ofFn (fun k : Fin (labels.length+1) => (labels[k.val]?).getD []) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn,Fin.val_mk]
    by_cases h : i<labels.length
    · simp [List.getElem_append_left h,List.getElem?_eq_getElem h]
    · have he : i=labels.length := by simpa using Nat.eq_of_lt_succ_of_not_lt (by simpa using hi') h
      subst i
      simp
lemma raw_coefficient_parameter_sparse_typed (n : ℕ) (labels : List (List ℚ)) :
    rawCoefficientParameterSparse (n,labels.map (List.map rationalEncodingData))=
      rawSparseSystemOfTyped (coefficientParameterSparse n labels) := by
  have hDefault : labels.map (List.map rationalEncodingData)++[[]]=
      (labels++[[]]).map (List.map rationalEncodingData) := by simp
  simp only [rawCoefficientParameterSparse,hDefault,List.map_map,Function.comp_def,
    raw_power_basis_sparse_typed]
  rw [range_map_eq_ofFn,labels_with_default_ofFn,List.map_ofFn]
  have hSplit {α : Type} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
      List.ofFn (Fin.addCases f g)=List.ofFn f++List.ofFn g := by
    exact List.ofFn_fin_append f g
  simp only [rawSparseSystemOfTyped,coefficientParameterSparse,hSplit,List.map_append,List.map_ofFn]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    exact congrArg (fun t => [t]) (raw_affine_linear_term_typed (r:=n+1) (1 : ℚ) i.castSucc)
  · apply congrArg List.ofFn
    funext k
    rfl
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientParameterSparseWord (x : ℕ × List (List RawRational)) : Word :=
  encodeNat (x.1+1)++encodeList (encodeList rawSparseTermWord) (rawCoefficientParameterSparse x)
lemma native_coefficient_parameter_sparse_word :
    ComputableTidilyInPolyTime coefficientParameterSparseWord encRawCoefficientParameters encBits := by
  have hi := id' (encIn := encRawCoefficientParameters)
  have hArity := unary_to_binary.comp (unary_add.comp (hi.fst'.prod (const (1 : ℕ))))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hArity)
    (hSystem.comp native_raw_coefficient_parameter_sparse)
lemma coefficient_parameter_sparse_word_typed (n : ℕ) (labels : List (List ℚ)) :
    coefficientParameterSparseWord (n,labels.map (List.map rationalEncodingData))=
      encodeSparse (coefficientParameterSparse n labels) := by
  unfold coefficientParameterSparseWord
  rw [raw_coefficient_parameter_sparse_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,List.flatMap_map,
    Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
def decodeAllRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤5 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeAllRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeAllRawGateBody (tag,w))
def decodeAllRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeAllRawGate) (decoderList decodeNat))
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_decode_all_raw_gate_body :
    ComputableTidilyInPolyTime decodeAllRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 5)) hOperation (const none)))
lemma native_decode_all_raw_gate :
    ComputableTidilyInPolyTime decodeAllRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_all_raw_gate_body
lemma native_decode_all_raw_circuit :
    ComputableTidilyInPolyTime decodeAllRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeAllRawGate native_decode_all_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
lemma decode_all_raw_gate_code {n : ℕ} (g : ArithmeticGate n)
    (rest : Word) :
    decodeAllRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderWith,decoderPair]
lemma decode_all_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (rest : Word) :
    decodeAllRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeAllRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeAllRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_all_raw_gate_code g tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeAllRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeAllRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawConstantLabels (gs : List FullRawGate) : List (List RawRational) :=
  (gs.filter (fun g => decide (g.1=1))).map (fun g => g.2.2.2)
def rawParameterConstantGate (n : ℕ) (labels : List (List RawRational))
    (g : FullRawGate) : FullRawGate :=
  if g.1=1 then fullRawVariable (n+labels.idxOf g.2.2.2) else g
def rawConstantParameterCircuit (C : FullRawCircuit) : FullRawCircuit :=
  let labels := rawConstantLabels C.2.1
  (C.1+(labels.length+1),(C.2.1.map (rawParameterConstantGate C.1 labels),C.2.2))
lemma native_raw_constant_labels :
    ComputableTidilyInPolyTime rawConstantLabels (encList encFullRawGate)
      (encList (encList encFullRawRational)) := by
  have hg := id' (encIn:=encFullRawGate)
  exact (map hg.snd'.snd'.snd').comp (filter (decide_eq' hg.fst' (const 1)))
lemma native_raw_parameter_constant_gate :
    ComputableTidilyInPolyTime
      (fun q : (ℕ × List (List RawRational)) × FullRawGate =>
        rawParameterConstantGate q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList (encList encFullRawRational))) encFullRawGate)
      encFullRawGate := by
  have hi := id' (encIn:=
    encPair (encPair encNat (encList (encList encFullRawRational))) encFullRawGate)
  have hIndex0 := unary_to_binary.comp
    ((idxOf (encList encFullRawRational)).comp (hi.fst'.snd'.prod hi.snd'.snd'.snd'.snd'))
  have hIndex : ComputableTidilyInPolyTime
      (fun q : (ℕ × List (List RawRational)) × FullRawGate => q.1.2.idxOf q.2.2.2.2)
      (encPair (encPair encNat (encList (encList encFullRawRational))) encFullRawGate) encNat := by
    apply hIndex0.of_enc_eq
    intro q
    simp only [Function.comp_def,List.idxOf,Bool.beq_eq_decide_eq]
  exact ite_decide (decide_eq' hi.snd'.fst' (const 1))
    (native_full_raw_variable.comp (binary_add' hi.fst'.fst' hIndex)) hi.snd'
lemma native_raw_constant_parameter_circuit :
    ComputableTidilyInPolyTime rawConstantParameterCircuit encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hLabels := native_raw_constant_labels.comp hi.snd'.fst'
  have hCount := unary_to_binary.comp ((length_list (encList encFullRawRational)).comp hLabels)
  have hParameters := hi.fst'.prod hLabels
  have hGates := mapWith native_raw_parameter_constant_gate hParameters hi.snd'.fst'
  exact (binary_add' hi.fst' (binary_add' hCount (const 1))).prod (hGates.prod hi.snd'.snd')
end APSCounting893.Main
end Component_35

section Component_36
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
end Component_36

section Component_37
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
end Component_37

section Component_38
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
end Component_38

section Component_39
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
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawSignedSyntax (r : Bool × ℕ) : Bool:= !r.1 || decide (0 < r.2)
lemma raw_signed_syntax_iff (r : Bool × ℕ) :
    rawSignedSyntax r=true ↔ rawSignedCanonical r := by
  rcases r with ⟨b,a⟩
  cases b <;> simp [rawSignedSyntax,rawSignedCanonical,Nat.pos_iff_ne_zero]
lemma native_raw_signed_syntax :
    ComputableTidilyInPolyTime rawSignedSyntax (encPair encBool encNat) encBool := by
  exact bool_or.comp ((bool_not.comp (fst encBool encNat)).prod (binary_lt' (const 0) (snd encBool encNat)))
def fullRawGateSyntax (n i : ℕ) (g : FullRawGate) : Bool :=
  decide (g.1 ≤ 4) &&
    if g.1=0 then decide (g.2.1 < n) else
      if g.1=1 then decide (g.2.2.2.length ≤ 1) &&
        g.2.2.2.all (fun r=>rawSignedSyntax r.1) else
          decide (g.2.1 < i ∧ g.2.2.1 < i)
lemma native_full_raw_gate_syntax :
    ComputableTidilyInPolyTime (fun q : (ℕ × ℕ) × FullRawGate=>fullRawGateSyntax q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encFullRawGate) encBool := by
  have hi:=id' (encIn:=encPair (encPair encNat encNat) encFullRawGate)
  have hn:=hi.fst'.fst'
  have hIndex:=hi.fst'.snd'
  have hg:=hi.snd'
  have hCs:=hg.snd'.snd'.snd'
  have hSigned:=allWithInput (test:=fun (_ : (ℕ × ℕ) × FullRawGate) (r : RawRational)=>rawSignedSyntax r.1)
    hCs (native_raw_signed_syntax.comp (snd (encPair (encPair encNat encNat) encFullRawGate) encFullRawRational).fst')
  have hSize:=unary_to_binary.comp ((length_list encFullRawRational).comp hCs)
  exact bool_and' (binary_le' hg.fst' (const 4))
    (ite_decide (decide_eq' hg.fst' (const 0)) (binary_lt' hg.snd'.fst' hn)
      (ite_decide (decide_eq' hg.fst' (const 1))
        (bool_and' (binary_le' hSize (const 1)) hSigned)
        (decide_and (binary_lt' hg.snd'.fst' hIndex) (binary_lt' hg.snd'.snd'.fst' hIndex))))
def fullRawCircuitSyntax (C : FullRawCircuit) : Bool :=
  decide (0 < C.1 ∧ C.2.2.length=C.1+1) &&
    ((List.range C.2.1.length).all (fun i=>fullRawGateSyntax C.1 i (C.2.1.getD i (fullRawConstant []))) &&
      C.2.2.all (fun o=>decide (o < C.2.1.length)))
lemma native_full_raw_circuit_syntax :
    ComputableTidilyInPolyTime fullRawCircuitSyntax encFullRawCircuit encBool := by
  have hi:=id' (encIn:=encFullRawCircuit)
  have hGs:=hi.snd'.fst'
  have hOs:=hi.snd'.snd'
  have hGLen:=(length_list encFullRawGate).comp hGs
  have hOLen:=unary_to_binary.comp ((length_list encNat).comp hOs)
  have hGates:=native_bounded_sum_range.comp hGLen
  have hs:=fst encFullRawCircuit encNat
  have hx:=snd encFullRawCircuit encNat
  have hGet:=listGetD_binary (encA:=encFullRawGate) (fullRawConstant []) (hGs.comp hs) hx
  have hGateTest:=native_full_raw_gate_syntax.comp (((hi.fst'.comp hs).prod hx).prod hGet)
  have hAll:=allWithInput (test:=fun (C : FullRawCircuit) (i : ℕ)=>
      fullRawGateSyntax C.1 i (C.2.1.getD i (fullRawConstant []))) hGates hGateTest
  have hOut:=allWithInput (test:=fun (C : FullRawCircuit) (o : ℕ)=>decide (o < C.2.1.length))
    hOs (binary_lt' hx (unary_to_binary.comp (hGLen.comp hs)))
  exact bool_and' (decide_and (binary_lt' (const 0) hi.fst')
    (decide_eq' hOLen (binary_add' hi.fst' (const 1)))) (bool_and' hAll hOut)
def fullRawSampleSyntax (s : FullRawSample) : Bool :=
  fullRawCircuitSyntax s.1 && (decide (s.2.length=s.1.1+s.1.1+(s.1.1+1)) &&
    s.2.all rawSignedSyntax)
lemma native_full_raw_sample_syntax :
    ComputableTidilyInPolyTime fullRawSampleSyntax encFullRawSample encBool := by
  have hi:=id' (encIn:=encFullRawSample)
  have hn:=hi.fst'.fst'
  have hLen:=unary_to_binary.comp ((length_list (encPair encBool encNat)).comp hi.snd')
  have hAll:=allWithInput (test:=fun (_ : FullRawSample) (r : Bool × ℕ)=>rawSignedSyntax r)
    hi.snd' (native_raw_signed_syntax.comp (snd encFullRawSample (encPair encBool encNat)))
  exact bool_and' (native_full_raw_circuit_syntax.comp hi.fst')
    (bool_and' (decide_eq' hLen (binary_add' (binary_add' hn hn) (binary_add' hn (const 1)))) hAll)
def fullSampleSyntaxWord (w : Word) : Bool :=
  decide (w=fullRawSampleWord (fullRawSampleData w)) && fullRawSampleSyntax (fullRawSampleData w)
lemma native_full_sample_syntax_word :
    ComputableTidilyInPolyTime fullSampleSyntaxWord encBits encBool :=
  bool_and' (decide_eq' (id' (encIn:=encBits)) (native_full_raw_sample_word.comp native_full_raw_sample_data))
    (native_full_raw_sample_syntax.comp native_full_raw_sample_data)
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def circuitValueStep {n : ℕ} (P : CoefficientPresentation)
    (acc : Option (List (CircuitFunctionField P n))) (g : ArithmeticGate n) :
    Option (List (CircuitFunctionField P n)):=do
  let prior←acc
  let value←gateValue P prior g
  return prior++[value]
lemma division_free_fold_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior : List (CircuitFunctionField P n))
    (hBound : ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i])
    (hNoDiv : ∀ g∈gs,circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ out,gs.foldl (circuitValueStep P) (some prior)=some out ∧
      out.length=prior.length+gs.length ∧
      ∀ v∈out,∃ p : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  induction gs generalizing prior with
  | nil=>exact ⟨prior,rfl,by simp,hPrior⟩
  | cons g gs ih=>
    have hHead : circuitGateReferencesBelow prior.length g:=by
      have hh:=hBound ⟨0,by simp⟩
      change circuitGateReferencesBelow (prior.length+0) g at hh
      simpa only [Nat.add_zero] using hh
    obtain ⟨v,hValue,p,hPoly⟩:=division_free_gate_polynomial_value P prior g hHead
      (hNoDiv g (by simp)) hPrior
    have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by
      simp [circuitValueStep,hValue]
    have hPriorNext : ∀ w∈prior++[v],∃ q : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) q=w:=by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hPrior w hw
      · have he : w=v:=List.mem_singleton.mp hw
        subst w
        exact ⟨p,hPoly⟩
    have hTail : ∀ i : Fin gs.length,
        circuitGateReferencesBelow ((prior++[v]).length+i.val) gs[i]:=by
      intro i
      have hh:=hBound ⟨i.val+1,by simpa only [List.length_cons] using Nat.add_lt_add_right i.isLt 1⟩
      change circuitGateReferencesBelow (prior.length+(i.val+1)) gs[i] at hh
      simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
    obtain ⟨out,hOut,hLen,hOutPoly⟩:=ih (prior++[v]) hTail
      (fun g hg=>hNoDiv g (by simp [hg])) hPriorNext
    refine ⟨out,?_,?_,hOutPoly⟩
    · rw [List.foldl_cons,hStep,hOut]
    · simp only [List.length_append,List.length_singleton] at hLen
      simp only [List.length_cons]
      omega
lemma wellformed_division_free_circuit_valid {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n)
    (hScalar : ∀ g∈C.gates,match g with | .constant cs=>P.ValidScalar cs | _=>True)
    (hBound : ∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i])
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g)
    (hOutput : ∀ o∈C.outputs,o < C.gates.length) : ValidCircuit P C := by
  classical
  obtain ⟨out,hFold,hLen,hPoly⟩:=division_free_fold_polynomial_values P C.gates []
    (by simpa only [List.length_nil,Nat.zero_add] using hBound) hNoDiv (by simp)
  have hValues : circuitValues P C=some out:=hFold
  have hLength : out.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  refine ⟨hScalar,out,hValues,?_⟩
  intro o ho
  have hO : o < out.length:=by rw [hLength];exact hOutput o ho
  obtain ⟨p,hP⟩:=hPoly out[o] (List.getElem_mem hO)
  exact ⟨out[o],p,List.getElem?_eq_getElem hO,hP⟩
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
namespace APSCounting893.Main
lemma gate_value_success_references_below {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n) (v : CircuitFunctionField P n)
    (hValue : gateValue P prior g=some v) : circuitGateReferencesBelow prior.length g := by
  classical
  cases g with
  | «variable» i | constant cs => trivial
  | add a b | sub a b | mul a b | div a b =>
    constructor
    · by_contra hBound
      have hNone : prior[a]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      simp [gateValue,hNone] at hValue
    · by_contra hBound
      have hNone : prior[b]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      cases hA : prior[a]? <;> simp [gateValue,hNone,hA] at hValue
lemma circuit_value_fold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (circuitValueStep P) none=none := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    rw [List.foldl_cons,show circuitValueStep P none g=none from rfl,ih]
lemma circuit_value_fold_success_bounds {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior out : List (CircuitFunctionField P n))
    (hFold : gs.foldl (circuitValueStep P) (some prior)=some out) :
    out.length=prior.length+gs.length ∧
      ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i] := by
  classical
  induction gs generalizing prior out with
  | nil=>
    have he : prior=out:=Option.some.inj hFold
    subst out
    exact ⟨by simp,fun i=>Fin.elim0 i⟩
  | cons g gs ih=>
    cases hGate : gateValue P prior g with
    | none=>
      have hStep : circuitValueStep P (some prior) g=none:=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep,circuit_value_fold_none] at hFold
      cases hFold
    | some v=>
      have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep] at hFold
      obtain ⟨hLen,hTail⟩:=ih (prior++[v]) out hFold
      constructor
      · simp only [List.length_append,List.length_singleton] at hLen
        simp only [List.length_cons]
        omega
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · change circuitGateReferencesBelow (prior.length+0) g
          simpa only [Nat.add_zero] using gate_value_success_references_below P prior g v hGate
        · have hh:=hTail j
          change circuitGateReferencesBelow (prior.length+(j.val+1)) gs[j]
          simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
lemma valid_circuit_reference_bounds {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C) :
    (∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i]) ∧
      (∀ o∈C.outputs,o < C.gates.length) := by
  obtain ⟨values,hValues,hOutputs⟩:=hValid.2
  obtain ⟨hLen,hRefs⟩:=circuit_value_fold_success_bounds P C.gates [] values hValues
  have hLength : values.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  constructor
  · simpa only [List.length_nil,Nat.zero_add] using hRefs
  · intro o ho
    obtain ⟨v,p,hGet,hPoly⟩:=hOutputs o ho
    have hBound : o < values.length:=by
      by_contra hBad
      have hNone : values[o]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      rw [hNone] at hGet
      cases hGet
    simpa only [hLength] using hBound
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
namespace APSCounting893.Main
lemma division_free_circuit_validity_characterization_proof (P : CoefficientPresentation)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _=>False | _=>True) :
    ValidCircuit P C ↔
      (∀ g∈C.gates,match g with | .constant cs=>P.ValidScalar cs | _=>True) ∧
      (∀ i : Fin C.gates.length,match C.gates[i] with
        | .add a b | .sub a b | .mul a b | .div a b=>a < i.val ∧ b < i.val
        | _=>True) ∧
      (∀ o∈C.outputs,o < C.gates.length) := by
  constructor
  · intro hValid
    obtain ⟨hReferences,hOutputs⟩:=valid_circuit_reference_bounds P C hValid
    exact ⟨hValid.1,hReferences,hOutputs⟩
  · rintro ⟨hScalar,hReferences,hOutputs⟩
    exact wellformed_division_free_circuit_valid P C hScalar hReferences hNoDiv hOutputs
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def fullRawRationalValue (r : RawRational) : ℚ := by
  classical
  exact if h : rawRationalCanonical r then canonicalRawRationalValue r h else 0
lemma full_raw_rational_value_code (r : RawRational) (h : rawRationalCanonical r) :
    encodeRat (fullRawRationalValue r)=fullRawRationalWord r := by
  classical
  simp only [fullRawRationalValue,dif_pos h,fullRawRationalWord]
  exact canonical_raw_rational_value_code r h
def fullRawGateWellFormed (n i : ℕ) (g : FullRawGate) : Prop :=
  g.1 ≤ 4 ∧ (g.1=0 → g.2.1 < n) ∧
    (g.1=1 → g.2.2.2.length ≤ 1 ∧ ∀ r∈g.2.2.2,rawRationalCanonical r) ∧
    (2 ≤ g.1 → g.2.1 < i ∧ g.2.2.1 < i)
noncomputable def fullRawGateToTyped (n : ℕ) (hPos : 0 < n) (g : FullRawGate) : ArithmeticGate n :=
  if g.1=0 then .variable ⟨min g.2.1 (n-1),by omega⟩ else
    if g.1=1 then .constant (g.2.2.2.map fullRawRationalValue) else
      if g.1=2 then .add g.2.1 g.2.2.1 else
        if g.1=3 then .sub g.2.1 g.2.2.1 else .mul g.2.1 g.2.2.1
lemma full_raw_gate_to_typed_no_division (n : ℕ) (hPos : 0 < n) (g : FullRawGate) :
    circuitGateNoDivision (fullRawGateToTyped n hPos g) := by
  unfold fullRawGateToTyped
  split <;> try trivial
  split <;> try trivial
  split <;> try trivial
  split <;> trivial
lemma full_raw_gate_to_typed_references (n i : ℕ) (hPos : 0 < n) (g : FullRawGate)
    (h : fullRawGateWellFormed n i g) :
    circuitGateReferencesBelow i (fullRawGateToTyped n hPos g) := by
  unfold fullRawGateToTyped
  split <;> try trivial
  split <;> try trivial
  have hBinary : 2 ≤ g.1 := by omega
  split <;> try exact h.2.2.2 hBinary
  split <;> exact h.2.2.2 hBinary
lemma full_raw_gate_to_typed_scalar (n i : ℕ) (hPos : 0 < n) (g : FullRawGate)
    (h : fullRawGateWellFormed n i g) :
    match fullRawGateToTyped n hPos g with
    | .constant cs=>CoefficientPresentation.ValidScalar .rational cs
    | _=>True := by
  by_cases hZero : g.1=0
  · simp [fullRawGateToTyped,hZero]
  by_cases hOne : g.1=1
  · simpa [fullRawGateToTyped,hZero,hOne,CoefficientPresentation.ValidScalar,CoefficientPresentation.degree] using (h.2.2.1 hOne).1
  by_cases hTwo : g.1=2
  · simp [fullRawGateToTyped,hZero,hOne,hTwo]
  by_cases hThree : g.1=3
  · simp [fullRawGateToTyped,hZero,hOne,hTwo,hThree]
  · simp [fullRawGateToTyped,hZero,hOne,hTwo,hThree]
lemma full_raw_gate_to_typed_word (n i : ℕ) (hPos : 0 < n) (g : FullRawGate)
    (h : fullRawGateWellFormed n i g) :
    (fullRawGateToTyped n hPos g).encode=fullRawGateWord g := by
  have hMap (hOne : g.1=1) : g.2.2.2.map (fun r=>encodeRat (fullRawRationalValue r))=
      g.2.2.2.map fullRawRationalWord := by
    apply List.map_congr_left
    intro r hr
    exact full_raw_rational_value_code r ((h.2.2.1 hOne).2 r hr)
  by_cases hZero : g.1=0
  · have hVar := h.2.1 hZero
    have hMin : min g.2.1 (n-1)=g.2.1 := Nat.min_eq_left (by omega)
    simp [fullRawGateToTyped,fullRawGateWord,hZero,hMin,ArithmeticGate.encode]
  by_cases hOne : g.1=1
  · have hCode : encodeList encodeRat (g.2.2.2.map fullRawRationalValue)=
        encodeList fullRawRationalWord g.2.2.2 := by
      simp only [encodeList,List.length_map,List.flatMap_map]
      apply congrArg (fun xs : List Word=>encodeNat g.2.2.2.length++xs.flatten)
      exact hMap hOne
    simpa [fullRawGateToTyped,fullRawGateWord,hZero,hOne,ArithmeticGate.encode] using
      congrArg (fun w : Word=>encodeNat 1++w) hCode
  by_cases hTwo : g.1=2
  · simp [fullRawGateToTyped,fullRawGateWord,ArithmeticGate.encode,hZero,hOne,hTwo]
  by_cases hThree : g.1=3
  · simp [fullRawGateToTyped,fullRawGateWord,ArithmeticGate.encode,hZero,hOne,hTwo,hThree]
  · have hBound := h.1
    have hFour : g.1=4 := by omega
    simp [fullRawGateToTyped,fullRawGateWord,ArithmeticGate.encode,hZero,hOne,hTwo,hThree,hFour]
noncomputable def fullRawCircuitToTyped (R : FullRawCircuit) (hPos : 0 < R.1) :
    ArithmeticCircuit R.1 :=
  ⟨R.2.1.map (fullRawGateToTyped R.1 hPos),R.2.2⟩
lemma full_raw_circuit_to_typed_no_division (R : FullRawCircuit) (hPos : 0 < R.1) :
    ∀ g∈(fullRawCircuitToTyped R hPos).gates,circuitGateNoDivision g := by
  intro g hg
  obtain ⟨raw,_,rfl⟩:=List.mem_map.mp hg
  exact full_raw_gate_to_typed_no_division R.1 hPos raw
lemma full_raw_circuit_to_typed_valid (R : FullRawCircuit) (hPos : 0 < R.1)
    (hGates : ∀ i : Fin R.2.1.length,fullRawGateWellFormed R.1 i.val R.2.1[i])
    (hOutputs : ∀ o∈R.2.2,o < R.2.1.length) :
    ValidCircuit .rational (fullRawCircuitToTyped R hPos) := by
  apply wellformed_division_free_circuit_valid
  · intro g hg
    obtain ⟨raw,hRaw,rfl⟩:=List.mem_map.mp hg
    obtain ⟨i,hi,hEq⟩:=List.getElem_of_mem hRaw
    exact full_raw_gate_to_typed_scalar R.1 i hPos raw (by simpa only [Fin.getElem_fin,hEq] using hGates ⟨i,hi⟩)
  · intro i
    have hIndex : i.val < R.2.1.length:=by simpa [fullRawCircuitToTyped] using i.isLt
    change circuitGateReferencesBelow i.val
      ((R.2.1.map (fullRawGateToTyped R.1 hPos))[i.val])
    rw [List.getElem_map]
    exact full_raw_gate_to_typed_references R.1 i.val hPos _ (hGates ⟨i.val,hIndex⟩)
  · exact full_raw_circuit_to_typed_no_division R hPos
  · simpa [fullRawCircuitToTyped] using hOutputs
lemma full_raw_circuit_to_typed_word (R : FullRawCircuit) (hPos : 0 < R.1)
    (hGates : ∀ i : Fin R.2.1.length,fullRawGateWellFormed R.1 i.val R.2.1[i]) :
    (fullRawCircuitToTyped R hPos).encode=fullRawCircuitWord R := by
  have hMap : R.2.1.map (fun g=>(fullRawGateToTyped R.1 hPos g).encode)=
      R.2.1.map fullRawGateWord := by
    apply List.map_congr_left
    intro raw hRaw
    obtain ⟨i,hi,hEq⟩:=List.getElem_of_mem hRaw
    exact full_raw_gate_to_typed_word R.1 i hPos raw (by simpa only [Fin.getElem_fin,hEq] using hGates ⟨i,hi⟩)
  simp only [ArithmeticCircuit.encode,fullRawCircuitToTyped,fullRawCircuitWord,
    encodeList,List.length_map,List.flatMap_map]
  exact congrArg (fun xs : List Word=>encodeNat R.1++
    (encodeNat R.2.1.length++xs.flatten)++(encodeNat R.2.2.length++R.2.2.flatMap encodeNat)) hMap
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
namespace APSCounting893.Main
def signedIntegerEncodingData (z : ℤ) : Bool × ℕ:=(decide (z < 0),z.natAbs)
lemma full_raw_sample_decode_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (xs : List ℤ) (rest : Word) :
    decodeFullRawSample (C.encode++encodeList encodeInt xs++rest)=
      some ((C.fullRaw,xs.map signedIntegerEncodingData),rest) := by
  have hSigned : decoderList decodeSignedNat (encodeList encodeInt xs++rest)=
      some (xs.map signedIntegerEncodingData,rest) := by
    apply decoderList_mapped_code decodeSignedNat encodeInt signedIntegerEncodingData xs
    · intro z _ tail
      exact decodeSignedNat_encodeInt z tail
    · intro z _
      simp [encodeInt]
  apply decoderPair_success decodeFullRawCircuit (decoderList decodeSignedNat) _
    (encodeList encodeInt xs++rest) rest C.fullRaw (xs.map signedIntegerEncodingData)
  · simpa only [List.append_assoc] using decode_full_raw_circuit_code C hNoDiv (encodeList encodeInt xs++rest)
  · exact hSigned
lemma full_raw_sample_data_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (xs : List ℤ) :
    fullRawSampleData (C.encode++encodeList encodeInt xs)=
      (C.fullRaw,xs.map signedIntegerEncodingData) := by
  unfold fullRawSampleData
  rw [←List.append_nil (C.encode++encodeList encodeInt xs),full_raw_sample_decode_typed C hNoDiv xs []]
  rfl
lemma full_raw_sample_word_typed {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) :
    fullRawSampleWord (C.fullRaw,xs.map signedIntegerEncodingData)=
      C.encode++encodeList encodeInt xs := by
  have hSigned : (fun z : ℤ=>encodeRawSigned (signedIntegerEncodingData z))=encodeInt:=by
    funext z
    rfl
  simp only [fullRawSampleWord,full_raw_circuit_word_typed,encodeList,List.length_map,
    List.flatMap_map,hSigned]
lemma full_raw_sample_data_encode (I : ReducedCircuit) (theta : SampleTuple I) :
    fullRawSampleData (encodeSample I theta)=
      (I.C.fullRaw,(List.ofFn theta).map signedIntegerEncodingData):=
  full_raw_sample_data_typed I.C I.divisionFree _
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
namespace APSCounting893.Main
def fullRawCircuitFraction (C : FullRawCircuit) (i : ℕ) : RawRational :=
  let g:=C.2.1.getD i (fullRawConstant [])
  if g.1=1 then g.2.2.2.getD 0 ((false,0),1) else ((false,0),1)
lemma full_raw_gate_syntax_true (n i : ℕ) (g : FullRawGate)
    (h : fullRawGateSyntax n i g=true)
    (hFraction : g.1=1 → ∀ r∈g.2.2.2,0 < r.2 ∧ Nat.Coprime r.1.2 r.2) :
    fullRawGateWellFormed n i g := by
  simp only [fullRawGateSyntax,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_,?_,?_⟩
  · intro hz
    simpa only [hz,if_pos,decide_eq_true_eq] using h.2
  · intro ho
    have hCs : g.2.2.2.length ≤ 1 ∧ ∀ r∈g.2.2.2,rawSignedSyntax r.1=true := by
      simpa [ho,List.all_eq_true] using h.2
    exact ⟨hCs.1,fun r hr=>⟨(hFraction ho r hr).1,(hFraction ho r hr).2,
      (raw_signed_syntax_iff r.1).mp (hCs.2 r hr)⟩⟩
  · intro hb
    have hz : g.1≠0:=by omega
    have ho : g.1≠1:=by omega
    simpa [hz,ho] using h.2
lemma full_raw_gate_syntax_of_wellformed (n i : ℕ) (g : FullRawGate)
    (h : fullRawGateWellFormed n i g) :
    fullRawGateSyntax n i g=true := by
  have hTag : decide (g.1 ≤ 4)=true:=decide_eq_true h.1
  by_cases hz : g.1=0
  · simp [fullRawGateSyntax,hTag,hz,h.2.1 hz]
  by_cases ho : g.1=1
  · have hLen:=(h.2.2.1 ho).1
    have hAll : g.2.2.2.all (fun r=>rawSignedSyntax r.1)=true:=by
      apply List.all_eq_true.mpr
      intro r hr
      exact (raw_signed_syntax_iff r.1).mpr ((h.2.2.1 ho).2 r hr).2.2
    simp [fullRawGateSyntax,hTag,hz,ho,hLen,hAll]
  · have hRefs:=h.2.2.2 (by omega : 2 ≤ g.1)
    simp [fullRawGateSyntax,hTag,hz,ho,hRefs]
lemma full_raw_typed_gate_wellformed {n : ℕ} (g : ArithmeticGate n) (i : ℕ)
    (hNoDiv : circuitGateNoDivision g) (hRefs : circuitGateReferencesBelow i g)
    (hScalar : ∀ cs,g=.constant cs → CoefficientPresentation.ValidScalar .rational cs) :
    fullRawGateWellFormed n i g.fullRaw := by
  cases g with
  | «variable» v =>
    exact ⟨by simp [ArithmeticGate.fullRaw,fullRawVariable,fullRawConstant,fullRawOperation],fun _=>v.isLt,by simp [ArithmeticGate.fullRaw,fullRawVariable],by simp [ArithmeticGate.fullRaw,fullRawVariable]⟩
  | constant cs =>
    refine ⟨by simp [ArithmeticGate.fullRaw,fullRawVariable,fullRawConstant,fullRawOperation],by simp [ArithmeticGate.fullRaw,fullRawConstant],?_,by simp [ArithmeticGate.fullRaw,fullRawConstant]⟩
    intro _
    refine ⟨?_,?_⟩
    · simpa [ArithmeticGate.fullRaw,fullRawConstant,CoefficientPresentation.ValidScalar,
        CoefficientPresentation.degree] using (hScalar cs rfl).1
    · intro r hr
      obtain ⟨q,_,rfl⟩:=List.mem_map.mp hr
      exact raw_rational_data_canonical q
  | add a b | sub a b | mul a b =>
    exact ⟨by simp [ArithmeticGate.fullRaw,fullRawVariable,fullRawConstant,fullRawOperation],by simp [ArithmeticGate.fullRaw,fullRawOperation],
      by simp [ArithmeticGate.fullRaw,fullRawOperation],fun _=>hRefs⟩
  | div a b =>cases hNoDiv
lemma full_raw_typed_circuit_syntax {n : ℕ} (C : ArithmeticCircuit n) (hPos : 0 < n)
    (hCount : C.outputs.length=n+1) (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) :
    fullRawCircuitSyntax C.fullRaw=true := by
  obtain ⟨hRefs,hOutputs⟩:=valid_circuit_reference_bounds .rational C hValid
  simp only [fullRawCircuitSyntax,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    ArithmeticCircuit.fullRaw,List.length_map]
  refine ⟨decide_eq_true ⟨hPos,hCount⟩,?_,?_⟩
  · intro i hi
    have hTyped : fullRawGateWellFormed n i (C.gates[i]).fullRaw:=
      full_raw_typed_gate_wellformed _ i (hNoDiv _ (List.getElem_mem hi))
        (hRefs ⟨i,hi⟩) (by
          intro cs hEq
          have hh:=hValid.1 _ (List.getElem_mem hi)
          simpa only [hEq] using hh)
    rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map]
    exact full_raw_gate_syntax_of_wellformed n i _ hTyped
  · intro o ho
    exact hOutputs o ho
lemma full_sample_syntax_word_encode (I : ReducedCircuit) (theta : SampleTuple I) :
    fullSampleSyntaxWord (encodeSample I theta)=true := by
  rw [fullSampleSyntaxWord,full_raw_sample_data_encode]
  have hCode:=full_raw_sample_word_typed I.C (List.ofFn theta)
  have hCircuit:=full_raw_typed_circuit_syntax I.C I.positive I.outputCount I.valid I.divisionFree
  have hSigned : ((List.ofFn theta).map signedIntegerEncodingData).all rawSignedSyntax=true:=by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hr
    exact (raw_signed_syntax_iff _).mpr (raw_signed_data_canonical z)
  have hWord : decide (encodeSample I theta=
      fullRawSampleWord (I.C.fullRaw,(List.ofFn theta).map signedIntegerEncodingData))=true:=
    decide_eq_true hCode.symm
  rw [hWord,Bool.true_and]
  simp only [fullRawSampleSyntax,hCircuit,Bool.true_and,List.length_map,List.length_ofFn,hSigned]
  simp [ArithmeticCircuit.fullRaw]
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_circuit_fraction :
    ComputableTidilyInPolyTime (fun q : FullRawCircuit × ℕ=>fullRawCircuitFraction q.1 q.2)
      (encPair encFullRawCircuit encNat) encFullRawRational := by
  have hc:=fst encFullRawCircuit encNat
  have hi:=snd encFullRawCircuit encNat
  have hg:=listGetD_binary (encA:=encFullRawGate) (fullRawConstant []) hc.snd'.fst' hi
  have hr:=listGetD_binary (encA:=encFullRawRational) ((false,0),1) hg.snd'.snd'.snd' (const 0)
  exact ite_decide (decide_eq' hg.fst' (const 1)) hr (const ((false,0),1))
lemma full_raw_circuit_syntax_wellformed (C : FullRawCircuit)
    (hSyntax : fullRawCircuitSyntax C=true)
    (hFraction : ∀ i,0 < (fullRawCircuitFraction C i).2 ∧
      Nat.Coprime (fullRawCircuitFraction C i).1.2 (fullRawCircuitFraction C i).2) :
    ∀ i : Fin C.2.1.length,fullRawGateWellFormed C.1 i.val C.2.1[i.val] := by
  intro i
  have hAll : ∀ j < C.2.1.length,
      fullRawGateSyntax C.1 j (C.2.1.getD j (fullRawConstant []))=true:=by
    have hh:=(Bool.and_eq_true_iff.mp hSyntax).2
    exact fun j hj=>List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).1 j (List.mem_range.mpr hj)
  have hGate : fullRawGateSyntax C.1 i.val C.2.1[i.val]=true := by
    simpa only [List.getD_eq_getElem _ _ i.isLt,Fin.getElem_fin] using hAll i.val i.isLt
  apply full_raw_gate_syntax_true C.1 i.val _ hGate
  intro hTag r hr
  have hSize : C.2.1[i.val].2.2.2.length ≤ 1 := by
    have hh:=(Bool.and_eq_true_iff.mp hGate).2
    have hz : C.2.1[i.val].1≠0:=by omega
    have hConst : (decide (C.2.1[i.val].2.2.2.length ≤ 1) &&
        C.2.1[i.val].2.2.2.all (fun r=>rawSignedSyntax r.1))=true:=by
      simpa [hTag] using hh
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hConst).1
  have hHead : C.2.1[i.val].2.2.2.getD 0 ((false,0),1)=r := by
    cases hc : C.2.1[i.val].2.2.2 with
    | nil=>simp [hc] at hr
    | cons a tail=>
      have ht : tail=[] := by
        have : tail.length=0:=by simp only [hc,List.length_cons] at hSize;omega
        exact List.length_eq_zero_iff.mp this
      have he : r=a:=by simpa [hc,ht] using hr
      simp [hc,ht,he]
  have hh:=hFraction i.val
  simpa only [fullRawCircuitFraction,List.getD_eq_getElem _ _ i.isLt,hTag,if_pos,hHead] using hh
end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
namespace APSCounting893.Main
lemma dimension_eq_iff_adjacent_thresholds {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C) (k : ℕ) :
    RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((k : ℕ∞) : WithBot ℕ∞) ↔
      ModularJacobianCertificate C k ∧ ¬ModularJacobianCertificate C (k+1) := by
  obtain ⟨r,hDimension,hCertificates⟩:=bounded_modular_dimension_certificates C hValid
  rw [hDimension,←hCertificates k,←hCertificates (k+1)]
  constructor
  · intro h
    have hr : r=k := by exact_mod_cast h
    omega
  · intro h
    have hr : r=k := by omega
    rw [hr]
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
namespace APSCounting893.Main
lemma raw_signed_integer_data (z : ℤ) :
    rawSignedInteger (signedIntegerEncodingData z)=z := by
  cases z with
  | ofNat n=>simp [rawSignedInteger,signedIntegerEncodingData]
  | negSucc n=>simp [rawSignedInteger,signedIntegerEncodingData];omega
lemma full_raw_signed_list_code (rs : List (Bool × ℕ))
    (hCanonical : ∀ r∈rs,rawSignedCanonical r) :
    encodeList encodeInt (rs.map rawSignedInteger)=encodeList encodeRawSigned rs := by
  have hMap : rs.map (fun r=>encodeInt (rawSignedInteger r))=rs.map encodeRawSigned:=by
    apply List.map_congr_left
    intro r hr
    exact raw_signed_integer_encode r (hCanonical r hr)
  simp only [encodeList,List.length_map,List.flatMap_map]
  exact congrArg (fun xs : List Word=>encodeNat rs.length++xs.flatten) hMap
lemma full_raw_sample_reconstruct (s : FullRawSample)
    (hSyntax : fullRawSampleSyntax s=true)
    (hFractions : ∀ i,0 < (fullRawCircuitFraction s.1 i).2 ∧
      Nat.Coprime (fullRawCircuitFraction s.1 i).1.2 (fullRawCircuitFraction s.1 i).2)
    (hDimension : ∀ hPos : 0 < s.1.1,
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials (fullRawCircuitToTyped s.1 hPos)))=
        ((s.1.1 : ℕ∞) : WithBot ℕ∞)) :
    ∃ (I : ReducedCircuit) (theta : SampleTuple I),fullRawSampleWord s=encodeSample I theta := by
  classical
  have hCircuit : fullRawCircuitSyntax s.1=true:=(Bool.and_eq_true_iff.mp hSyntax).1
  have hHeader : 0 < s.1.1 ∧ s.1.2.2.length=s.1.1+1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hCircuit).1
  have hGates:=full_raw_circuit_syntax_wellformed s.1 hCircuit hFractions
  have hOutputs : ∀ o∈s.1.2.2,o < s.1.2.1.length:=by
    have hh:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCircuit).2).2
    simpa only [List.all_eq_true,decide_eq_true_eq] using hh
  let I : ReducedCircuit:=
    { n:=s.1.1
      positive:=hHeader.1
      C:=fullRawCircuitToTyped s.1 hHeader.1
      outputCount:=hHeader.2
      valid:=full_raw_circuit_to_typed_valid s.1 hHeader.1 hGates hOutputs
      divisionFree:=full_raw_circuit_to_typed_no_division s.1 hHeader.1
      dimension:=hDimension hHeader.1 }
  have hTail : (decide (s.2.length=s.1.1+s.1.1+(s.1.1+1)) && s.2.all rawSignedSyntax)=true:=
    (Bool.and_eq_true_iff.mp hSyntax).2
  have hLength : s.2.length=I.n+I.n+(I.n+1):=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hTail).1
  have hCanonical : ∀ r∈s.2,rawSignedCanonical r:=by
    intro r hr
    exact (raw_signed_syntax_iff r).mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hTail).2 r hr)
  let zs : List ℤ:=s.2.map rawSignedInteger
  have hZLength : zs.length=I.n+I.n+(I.n+1):=by simpa only [zs,List.length_map] using hLength
  let theta : SampleTuple I:=fun j=>zs[Fin.cast hZLength.symm j]
  have hTheta : List.ofFn theta=zs:=by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hZLength.symm
    · intro i hi hj
      simp only [List.getElem_ofFn,theta,Fin.getElem_fin,Fin.val_cast]
  refine ⟨I,theta,?_⟩
  change fullRawCircuitWord s.1++encodeList encodeRawSigned s.2=
    (fullRawCircuitToTyped s.1 hHeader.1).encode++encodeList encodeInt (List.ofFn theta)
  rw [full_raw_circuit_to_typed_word s.1 hHeader.1 hGates,hTheta,full_raw_signed_list_code s.2 hCanonical]
end APSCounting893.Main
end Component_49

section Component_50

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
end Component_50

section Component_51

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
end Component_51

section Component_52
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
end Component_52

section Component_53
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
end Component_53

section Component_54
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
end Component_54

section Component_55
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w<t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w<t}=
      lowBits s '' {n : ℕ | n<t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n<t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n<t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w<2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t≤ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w<t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t≤ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t≤2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w<t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w<2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString
def sampleCircuitFraction (z : Word) : RawRational :=
  fullRawCircuitFraction (fullRawSampleData (unframe z)).1 (ofBits (dropFrame z))
lemma native_sample_circuit_fraction :
    ComputableTidilyInPolyTime sampleCircuitFraction encBits encFullRawRational := by
  have hData:=native_full_raw_sample_data.comp ComputableTidilyInPolyTime.unframe
  have hIndex:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hArgs:=hData.fst'.prod hIndex
  have hResult:=native_full_raw_circuit_fraction.comp hArgs
  apply hResult.of_enc_eq
  intro z
  simp only [sampleCircuitFraction,Function.comp_apply]
lemma full_raw_circuit_fraction_outside (C : FullRawCircuit) (i : ℕ) (h : C.2.1.length ≤ i) :
    fullRawCircuitFraction C i=((false,0),1) := by
  simp [fullRawCircuitFraction,List.getD_eq_getElem?_getD,List.getElem?_eq_none h,fullRawConstant]
lemma circuit_fractions_iff_fixed_word (C : FullRawCircuit) (W : ℕ)
    (hBound : C.2.1.length < 2^W) :
    (∀ i,0 < (fullRawCircuitFraction C i).2 ∧
      Nat.Coprime (fullRawCircuitFraction C i).1.2 (fullRawCircuitFraction C i).2) ↔
    ∀ w : Word,w.length=W →
      0 < (fullRawCircuitFraction C (ofBits w)).2 ∧
      Nat.Coprime (fullRawCircuitFraction C (ofBits w)).1.2
        (fullRawCircuitFraction C (ofBits w)).2 := by
  constructor
  · intro h w _
    exact h _
  · intro h i
    by_cases hi : i < C.2.1.length
    · have hI : i < 2^W:=hi.trans hBound
      have hWord:=h (lowBits W i) (length_lowBits W i)
      have hValue : ofBits (lowBits W i)=i:=by
        rw [ofBits_eq_lsbValue,lsbValue_lowBits hI]
      simpa only [hValue] using hWord
    · rw [full_raw_circuit_fraction_outside C i (by omega)]
      exact ⟨by decide,by decide⟩
lemma sample_circuit_fractions_in_ch :
    AtCHLevel 6 (fun x=>∀ i,0 < (fullRawCircuitFraction (fullRawSampleData x).1 i).2 ∧
      Nat.Coprime (fullRawCircuitFraction (fullRawSampleData x).1 i).1.2
        (fullRawCircuitFraction (fullRawSampleData x).1 i).2) := by
  have hFraction:=native_sample_circuit_fraction
  have hCoprime:=native_positive_coprime_in_ch
    (fun z=>(sampleCircuitFraction z).1.2) (fun z=>(sampleCircuitFraction z).2)
    hFraction.fst'.snd' hFraction.snd'
  have hCount:=unary_to_binary.comp
    ((length_list encFullRawGate).comp native_full_raw_sample_data.fst'.snd'.fst')
  obtain ⟨c,d,hSize⟩:=hCount.polyBounded_length.exists_le
  have hBound (x : Word) : (fullRawSampleData x).1.2.1.length < 2^polyBound (c+1) d x.length:=by
    have hBits : ((fullRawSampleData x).1.2.1.length).bits.length ≤ polyBound c d x.length:=by
      simpa only [encNat_apply,encBits_apply,polyBound,Function.comp_def] using hSize x
    have hClock : polyBound c d x.length ≤ polyBound (c+1) d x.length:=
      Nat.mul_le_mul_right _ (Nat.le_succ c)
    have hSize' : Nat.size (fullRawSampleData x).1.2.1.length ≤ polyBound (c+1) d x.length:=by
      simpa only [Nat.size_eq_bits_len] using hBits.trans hClock
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hSize')
  have hQuery : ComputableTidilyInPolyTime (fun z : Word=>[false,false]++z) encBits encBits:=
    bitsAppend (const [false,false]) (id' (encIn:=encBits))
  have hAll:=hCoprime.native_tagged_forall (fun z=>[false,false]++z)
    hQuery.computableInPolyTime (c+1) d (by omega)
  have hLanguage :
      (fun x=>∀ w : Word,w.length=polyBound (c+1) d x.length →
        taggedOracle (fun z=>0 < (sampleCircuitFraction z).2 ∧
          Nat.Coprime (sampleCircuitFraction z).1.2 (sampleCircuitFraction z).2)
            ([false,false]++pairWord x w))=
      (fun x=>∀ i,0 < (fullRawCircuitFraction (fullRawSampleData x).1 i).2 ∧
        Nat.Coprime (fullRawCircuitFraction (fullRawSampleData x).1 i).1.2
          (fullRawCircuitFraction (fullRawSampleData x).1 i).2) := by
    funext x
    apply propext
    simpa only [List.cons_append,List.nil_append,taggedOracle,sampleCircuitFraction,
      unframe_pairWord,dropFrame_pairWord] using
      (circuit_fractions_iff_fixed_word (fullRawSampleData x).1
        (polyBound (c+1) d x.length) (hBound x)).symm
  rw [hLanguage] at hAll
  exact hAll
end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
namespace APSCounting893.Main
lemma full_raw_rational_value_typed (q : ℚ) :
    fullRawRationalValue (rationalEncodingData q)=q := by
  have hCanonical : rawRationalCanonical (rationalEncodingData q):=raw_rational_data_canonical q
  classical
  simp only [fullRawRationalValue,dif_pos hCanonical]
  apply Rat.ext
  · change rawSignedInteger (signedIntegerEncodingData q.num)=q.num
    exact raw_signed_integer_data q.num
  · rfl
lemma full_raw_gate_to_typed_roundtrip {n : ℕ} (hPos : 0 < n) (g : ArithmeticGate n)
    (hNoDiv : circuitGateNoDivision g) :
    fullRawGateToTyped n hPos g.fullRaw=g := by
  cases g with
  | «variable» v =>
    have hMin : min v.val (n-1)=v.val:=Nat.min_eq_left (by have hh:=v.isLt;omega)
    simp only [ArithmeticGate.fullRaw,fullRawVariable,fullRawGateToTyped,if_pos,hMin,Fin.eta]
  | constant cs =>
    have hMap : (cs.map rationalEncodingData).map fullRawRationalValue=cs:=by
      simp only [List.map_map,Function.comp_def,full_raw_rational_value_typed]
      exact List.map_id cs
    simp [ArithmeticGate.fullRaw,fullRawConstant,fullRawGateToTyped,hMap]
  | add a b | sub a b | mul a b =>
    simp [ArithmeticGate.fullRaw,fullRawOperation,fullRawGateToTyped]
  | div a b=>cases hNoDiv
lemma full_raw_circuit_to_typed_roundtrip {n : ℕ} (hPos : 0 < n) (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) :
    fullRawCircuitToTyped C.fullRaw hPos=C := by
  have hGates : (C.gates.map ArithmeticGate.fullRaw).map (fullRawGateToTyped n hPos)=C.gates:=by
    rw [List.map_map]
    conv_rhs=>rw [←List.map_id C.gates]
    apply List.map_congr_left
    intro g hg
    exact full_raw_gate_to_typed_roundtrip hPos g (hNoDiv g hg)
  cases C with
  | mk gates outputs=>
    change ArithmeticCircuit.mk ((gates.map ArithmeticGate.fullRaw).map (fullRawGateToTyped n hPos)) outputs=
      ArithmeticCircuit.mk gates outputs
    rw [hGates]
lemma full_raw_typed_circuit_fractions {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    0 < (fullRawCircuitFraction C.fullRaw i).2 ∧
      Nat.Coprime (fullRawCircuitFraction C.fullRaw i).1.2 (fullRawCircuitFraction C.fullRaw i).2 := by
  by_cases hi : i < C.gates.length
  · have hLength : i < C.fullRaw.2.1.length:=by simpa [ArithmeticCircuit.fullRaw] using hi
    have hGet : C.fullRaw.2.1.getD i (fullRawConstant [])=(C.gates[i]).fullRaw:=by
      change (C.gates.map ArithmeticGate.fullRaw).getD i (fullRawConstant [])=_
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),List.getElem_map]
    unfold fullRawCircuitFraction
    rw [hGet]
    cases C.gates[i] with
    | constant cs=>
      cases cs with
      | nil=>simp [ArithmeticGate.fullRaw,fullRawConstant]
      | cons q cs=>
        simpa [ArithmeticGate.fullRaw,fullRawConstant,rationalEncodingData] using
          (show 0 < q.den ∧ Nat.Coprime q.num.natAbs q.den from ⟨q.den_pos,q.reduced⟩)
    | «variable» v | add a b | sub a b | mul a b | div a b =>
      simp [ArithmeticGate.fullRaw,fullRawVariable,fullRawOperation]
  · rw [full_raw_circuit_fraction_outside C.fullRaw i (by simpa [ArithmeticCircuit.fullRaw] using Nat.le_of_not_gt hi)]
    exact ⟨by decide,by decide⟩
end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_coordinate_data_injective :
    Function.Injective (List.map rationalEncodingData) := by
  intro cs ds h
  have he := congrArg (List.map fullRawRationalValue) h
  simpa only [List.map_map,Function.comp_def,full_raw_rational_value_typed,List.map_id'] using he
lemma idxOf_coordinate_data (labels : List (List ℚ)) (cs : List ℚ) :
    (labels.map (List.map rationalEncodingData)).idxOf (cs.map rationalEncodingData)=labels.idxOf cs := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    by_cases h : a=cs
    · subst a
      simp
    · have he : a.map rationalEncodingData ≠ cs.map rationalEncodingData :=
        fun hh => h (rational_coordinate_data_injective hh)
      simp [List.idxOf_cons_ne,h,he,ih]
lemma raw_constant_labels_typed {n : ℕ} (gs : List (ArithmeticGate n)) :
    rawConstantLabels (gs.map ArithmeticGate.fullRaw)=
      (gs.filterMap (fun g => match g with | .constant cs => some cs | _ => none)).map
        (List.map rationalEncodingData) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [rawConstantLabels] at ih
    cases g <;> simp [rawConstantLabels,ArithmeticGate.fullRaw,fullRawVariable,fullRawConstant,
      fullRawOperation,ih]
lemma raw_parameter_constant_gate_typed {n : ℕ} (C : ArithmeticCircuit n) (g : ArithmeticGate n) :
    rawParameterConstantGate n (C.constantLabels.map (List.map rationalEncodingData)) g.fullRaw=
      (g.parameterizeConstant C.constantLabels).fullRaw := by
  cases g <;> simp [rawParameterConstantGate,ArithmeticGate.fullRaw,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.parameterizeConstant,idxOf_coordinate_data]
lemma raw_constant_parameter_circuit_typed {n : ℕ} (C : ArithmeticCircuit n) :
    rawConstantParameterCircuit C.fullRaw=(constantParameterCircuit C).fullRaw := by
  have hLabels : rawConstantLabels (C.gates.map ArithmeticGate.fullRaw)=
      C.constantLabels.map (List.map rationalEncodingData) := raw_constant_labels_typed C.gates
  simp only [rawConstantParameterCircuit,ArithmeticCircuit.fullRaw,hLabels,List.length_map]
  congr 1
  congr 1
  change (C.gates.map ArithmeticGate.fullRaw).map
      (rawParameterConstantGate n (C.constantLabels.map (List.map rationalEncodingData)))=
    (C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels)).map ArithmeticGate.fullRaw
  simp only [List.map_map]
  apply List.map_congr_left
  intro g _
  exact raw_parameter_constant_gate_typed C g
end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientLiftRawData (x : Word) : ℕ × List (List RawRational) :=
  let C := (((decodeAllRawCircuit x).getD ((0,([],[])),[])).1)
  (min C.1 (C.2.1.length+1),rawConstantLabels C.2.1)
lemma native_coefficient_lift_raw_data :
    ComputableTidilyInPolyTime coefficientLiftRawData encBits encRawCoefficientParameters := by
  have hC := (optionGetDWithInput native_decode_all_raw_circuit
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  have hBound := unary_add.comp (((length_list encFullRawGate).comp hC.snd'.fst').prod (const (1 : ℕ)))
  have hBoundBinary := unary_to_binary.comp hBound
  have hMin0 := ite_decide (binary_le' hC.fst' hBoundBinary) hC.fst' hBoundBinary
  have hClamp : ComputableTidilyInPolyTime
      (fun x : Word =>
        let C := (((decodeAllRawCircuit x).getD ((0,([],[])),[])).1)
        min C.1 (C.2.1.length+1)) encBits encNat := by
    apply hMin0.of_enc_eq
    intro x
    dsimp only
    split_ifs with h
    · exact congrArg encNat (min_eq_left h)
    · exact congrArg encNat (min_eq_right (Nat.le_of_not_ge h))
  have hUnary := binary_to_unary_bounded hClamp hBound (fun _ => Nat.min_le_right _ _)
  exact hUnary.prod (native_raw_constant_labels.comp hC.snd'.fst')
lemma coefficient_lift_raw_data_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    coefficientLiftRawData C.encode=(n,C.constantLabels.map (List.map rationalEncodingData)) := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [coefficientLiftRawData,hDecode,Option.getD_some,ArithmeticCircuit.fullRaw,
    List.length_map,min_eq_left hCompact]
  congr 1
  exact raw_constant_labels_typed C.gates
lemma uniform_coefficient_lift_circuit_encoding_proof :
    ∃ f : Word → Word,ComputableTidilyInPolyTime f encBits encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),n≤C.gates.length+1 →
        f C.encode=(coefficientLiftCircuit C).encode := by
  obtain ⟨parameter,hParameter,hParameterCode⟩ := uniform_constant_parameter_circuit_encoding
  obtain ⟨sparse,hSparse,hSparseCode⟩ := uniform_sparse_circuit_encoding
  obtain ⟨compose,hCompose,hComposeCode⟩ := uniform_circuit_composition_encoding
  let lifted : Word → Word := fun x => (compose
    (pairWord ([false,false,false]++parameter x)
      (sparse ([true,false,false]++coefficientParameterSparseWord (coefficientLiftRawData x))))).drop 3
  have hInput := bitsAppend (const [false,false,false]) hParameter
  have hB := hSparse.comp (bitsAppend (const [true,false,false])
    (native_coefficient_parameter_sparse_word.comp native_coefficient_lift_raw_data))
  have hPair := bitsAppend ((bitsFrame encBits).comp hInput) hB
  have hLifted : ComputableTidilyInPolyTime lifted encBits encBits :=
    bitsDropWithInput (hCompose.comp hPair) (const (3 : ℕ))
  refine ⟨lifted,hLifted,?_⟩
  intro n C hCompact
  dsimp only [lifted]
  rw [hParameterCode n C,coefficient_lift_raw_data_typed C hCompact,
    coefficient_parameter_sparse_word_typed]
  have hSparseRat := hSparseCode .rational (n+1) (coefficientParameterSparse n C.constantLabels)
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append] at hSparseRat
  simp only [List.cons_append,List.nil_append]
  rw [hSparseRat]
  have hComposeRat := hComposeCode .rational (n+(C.constantLabels.length+1)) (n+1)
    (constantParameterCircuit C) (sparseToArithmeticCircuit (coefficientParameterSparse n C.constantLabels))
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append] at hComposeRat
  rw [hComposeRat]
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  rfl
end APSCounting893.Main
end Component_60

open APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
theorem solution :
    ∃ f : Word → Word,ComputableTidilyInPolyTime f encBits encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),n≤C.gates.length+1 →
        f C.encode=(coefficientLiftCircuit C).encode := by
  exact APSCounting893.Main.uniform_coefficient_lift_circuit_encoding_proof 
