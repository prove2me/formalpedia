-- Prove2me | solution 1 for APSCounting893.Main.coefficient_source_bits_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:21.719407+00:00
-- url     : https://prove2.me/submissions/ede1b19e-c945-40ec-989c-956fd2cdecff

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_34.hex_f1.Def_APSCounting893_Main_ModularJacobianData
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_a6.hex_21.Thm_APSCounting893_Main_native_polynomial_simulation
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_43.hex_62.Thm_APSCounting893_Main_uniform_crt_to_binary_from_short_residues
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
    decodeSignedNat (encodeInt z++rest)=some ((decide (z < 0),z.natAbs),rest) := by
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
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num < 0),q.num.natAbs),q.den),rest) := by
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
namespace APSCounting893.Main

/-- Binary repeated squaring keeps every running value reduced modulo max(2,p). -/
def modularPowerStep (p : ℕ) (state : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (if b then state.1*state.2%max 2 p else state.1%max 2 p,
    state.2*state.2%max 2 p)

def modularPower (a e p : ℕ) : ℕ :=
  (e.bits.foldl (modularPowerStep p) (1%max 2 p,a%max 2 p)).1

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma modularPowerStep_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (modularPowerStep p z b).1 < max 2 p ∧ (modularPowerStep p z b).2 < max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  cases b <;> exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

lemma modularPowerFold_bound (p : ℕ) (w : List Bool) (z : ℕ × ℕ)
    (hz : z.1 < max 2 p ∧ z.2 < max 2 p) :
    (w.foldl (modularPowerStep p) z).1 < max 2 p ∧
      (w.foldl (modularPowerStep p) z).2 < max 2 p := by
  induction w generalizing z with
  | nil => exact hz
  | cons b w ih => exact ih _ (modularPowerStep_bound p z b)

lemma modularPowerFold_cast (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    ((w.foldl (modularPowerStep p) z).1 : ZMod (max 2 p))=
      (z.1 : ZMod (max 2 p))*(z.2 : ZMod (max 2 p))^(ofBits w) := by
  induction w generalizing z with
  | nil => simp [ofBits]
  | cons b w ih =>
    rw [List.foldl_cons,ih]
    cases b with
    | false =>
      simp only [modularPowerStep,Bool.false_eq_true,ite_false,ofBits,List.foldr_cons,Nat.bit_false,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul]
    | true =>
      simp only [modularPowerStep,ite_true,ofBits,List.foldr_cons,Nat.bit_true,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul,pow_succ]
      ring

lemma modularPowerFold_value (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    (w.foldl (modularPowerStep p) z).1 % max 2 p=
      (z.1*z.2^(ofBits w))%max 2 p := by
  have hh := modularPowerFold_cast p w z
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa only [Nat.cast_mul,Nat.cast_pow] using hh)

lemma modularPower_eq_pow_mod (a e p : ℕ) : modularPower a e p=a^e%max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  have hb := (modularPowerFold_bound p e.bits (1%max 2 p,a%max 2 p)
    ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩).1
  change modularPower a e p < max 2 p at hb
  have hv : (modularPower a e p : ZMod (max 2 p))=(a : ZMod (max 2 p))^e := by
    simpa only [modularPower,ofBits,Nat.foldr_bit_bits,ZMod.natCast_mod,Nat.cast_one,one_mul]
      using modularPowerFold_cast p e.bits (1%max 2 p,a%max 2 p)
  have hh := (ZMod.natCast_eq_natCast_iff' (modularPower a e p) (a^e) (max 2 p)).mp
    (by simpa only [Nat.cast_pow] using hv)
  rwa [Nat.mod_eq_of_lt hb] at hh

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_power_modulus : ComputableTidilyInPolyTime (fun p : ℕ => max 2 p) encNat encNat := by
  have hi := id' (encIn:=encNat)
  have hc := binary_le' (const 2) hi
  have hh := ite_decide hc hi (const 2)
  apply hh.of_enc_eq
  intro p
  by_cases hp : 2 ≤ p
  · simp only [if_pos hp,max_eq_right hp]
  · simp only [if_neg hp,max_eq_left (by omega : p ≤ 2)]

lemma native_modularPowerStep : ComputableTidilyInPolyTime
    (fun q : (ℕ × (ℕ × ℕ)) × Bool => modularPowerStep q.1.1 q.1.2 q.2)
    (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat) := by
  have hi := id' (encIn:=encPair (encPair encNat (encPair encNat encNat)) encBool)
  have hp := native_power_modulus.comp hi.fst'.fst'
  have hs := hi.fst'.snd'.fst'
  have ht := hi.fst'.snd'.snd'
  have hyes := binary_mod' (binary_mul' hs ht) hp
  have hno := binary_mod' hs hp
  have hfirst := hi.snd'.cond hyes hno
  have hsecond := binary_mod' (binary_mul' ht ht) hp
  exact hfirst.prod hsecond

lemma power_modulus_bits (p : ℕ) : (max 2 p).bits.length ≤ p.bits.length+2 := by
  by_cases hp : 2 ≤ p
  · rw [max_eq_right hp];omega
  · rw [max_eq_left (by omega : p ≤ 2)]
    change 2 ≤ p.bits.length+2
    omega

lemma modularPowerStep_encoding_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (encPair encNat encNat (modularPowerStep p z b)).length ≤ 3*p.bits.length+7 := by
  have hz := modularPowerStep_bound p z b
  have hsize (v : ℕ) (hv : v < max 2 p) : v.bits.length ≤ p.bits.length+2 := by
    have hh : v.bits.length ≤ (max 2 p).bits.length := by
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.le_of_lt hv)
    exact hh.trans (power_modulus_bits p)
  have h1 := hsize _ hz.1
  have h2 := hsize _ hz.2
  simp only [length_encPair,encNat_apply]
  omega

lemma native_modularPower : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modularPower q.2.1 q.2.2 q.1)
    (encPair encNat (encPair encNat encNat)) encNat := by
  let encI := encPair encNat (encPair encNat encNat)
  have hinput := id' (encIn:=encI)
  have hp := native_power_modulus.comp hinput.fst'
  have hinit := (binary_mod' (const 1) hp).prod (binary_mod' hinput.snd'.fst' hp)
  have hlist := natBits.comp hinput.snd'.snd'
  have hi := fst (encPair encI (encPair encNat encNat)) encBool
  have hb := snd (encPair encI (encPair encNat encNat)) encBool
  have hstep := native_modularPowerStep.comp ((hi.fst'.fst'.prod hi.snd').prod hb)
  have hfold : ComputableTidilyInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => q.2.2.bits.foldl (modularPowerStep q.1)
        (1%max 2 q.1,q.2.1%max 2 q.1)) encI (encPair encNat encNat) := by
    apply foldlWithInput_of_bounded_growth (growth:=fun q : ℕ × (ℕ × ℕ) => 3*q.1.bits.length+7)
      hinit ⟨hlist,hstep,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 10 1 ?_,?_⟩
    · intro q
      have hp := length_le_encPair_left encNat (encPair encNat encNat) q
      simp only [encNat_apply] at hp
      simp only [pow_one]
      dsimp only [encI]
      omega
    · intro q z b _
      exact (modularPowerStep_encoding_bound q.1 z b).trans (Nat.le_add_left _ _)
  exact hfold.fst'

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main

abbrev GeometricPair := ℕ × ℕ
abbrev GeometricState := GeometricPair × GeometricPair

def geometricCompose (p : ℕ) (a b : GeometricPair) : GeometricPair :=
  (a.1*b.1%max 2 p,(a.2+a.1*b.2)%max 2 p)
def modularGeometricStep (p : ℕ) (s : GeometricState) (b : Bool) : GeometricState :=
  (if b then geometricCompose p s.1 s.2 else (s.1.1%max 2 p,s.1.2%max 2 p),
    geometricCompose p s.2 s.2)
def modularGeometricSum (B N p : ℕ) : ℕ :=
  (N.bits.foldl (modularGeometricStep p)
    ((1%max 2 p,0),(B%max 2 p,1%max 2 p))).1.2

structure AffineBlock (R : Type) where
  factor : R
  offset : R
  deriving DecidableEq
namespace AffineBlock
variable {R : Type} [CommSemiring R]
instance : One (AffineBlock R) := ⟨⟨1,0⟩⟩
instance : Mul (AffineBlock R) := ⟨fun a b=>⟨a.factor*b.factor,a.offset+a.factor*b.offset⟩⟩
instance : Monoid (AffineBlock R) where
  one_mul a := by
    change (⟨1*a.factor,0+1*a.offset⟩ : AffineBlock R)=a
    cases a
    simp
  mul_one a := by
    change (⟨a.factor*1,a.offset+a.factor*0⟩ : AffineBlock R)=a
    cases a
    simp
  mul_assoc a b c := by
    change (⟨(a.factor*b.factor)*c.factor,(a.offset+a.factor*b.offset)+(a.factor*b.factor)*c.offset⟩ : AffineBlock R)=
      ⟨a.factor*(b.factor*c.factor),a.offset+a.factor*(b.offset+b.factor*c.offset)⟩
    simp only [mul_assoc,mul_add,add_assoc]
@[simp] lemma mul_factor (a b : AffineBlock R) : (a*b).factor=a.factor*b.factor := rfl
@[simp] lemma mul_offset (a b : AffineBlock R) : (a*b).offset=a.offset+a.factor*b.offset := rfl
@[simp] lemma one_factor : (1 : AffineBlock R).factor=1 := rfl
@[simp] lemma one_offset : (1 : AffineBlock R).offset=0 := rfl
lemma pow_block (B : R) (N : ℕ) :
    (⟨B,1⟩ : AffineBlock R)^N=⟨B^N,∑ i ∈ Finset.range N,B^i⟩ := by
  induction N with
  | zero=>simp only [pow_zero,Finset.range_zero,Finset.sum_empty];rfl
  | succ N ih=>
    rw [pow_succ,ih]
    simp only [pow_succ,Finset.sum_range_succ]
    change (⟨B^N*B,(∑ i ∈ Finset.range N,B^i)+B^N*1⟩ : AffineBlock R)=_
    simp only [mul_one]
end AffineBlock
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def monoidBinaryStep {M : Type} [Monoid M] (z : M × M) (b : Bool) : M × M :=
  (if b then z.1*z.2 else z.1,z.2*z.2)
lemma monoidBinaryFold_value {M : Type} [Monoid M] (w : List Bool) (z : M × M) :
    (w.foldl monoidBinaryStep z).1=z.1*z.2^(ofBits w) := by
  induction w generalizing z with
  | nil=>simp [ofBits]
  | cons b w ih=>
    rw [List.foldl_cons,ih]
    cases b with
    | false=>
      simp only [monoidBinaryStep,Bool.false_eq_true,ite_false,ofBits,List.foldr_cons,Nat.bit_false]
      rw [←pow_two,←pow_mul]
    | true=>
      simp only [monoidBinaryStep,ite_true,ofBits,List.foldr_cons,Nat.bit_true]
      rw [←pow_two,←pow_mul,pow_succ']
      exact mul_assoc _ _ _
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def geometricCast (p : ℕ) (s : GeometricPair) : AffineBlock (ZMod (max 2 p)) := ⟨s.1,s.2⟩
lemma geometricCompose_cast (p : ℕ) (a b : GeometricPair) :
    geometricCast p (geometricCompose p a b)=geometricCast p a*geometricCast p b := by
  change (⟨(a.1*b.1%max 2 p : ℕ),(a.2+a.1*b.2)%max 2 p⟩ : AffineBlock (ZMod (max 2 p)))=_
  simp only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add]
  rfl
lemma modularGeometricStep_cast (p : ℕ) (s : GeometricState) (b : Bool) :
    (geometricCast p (modularGeometricStep p s b).1,geometricCast p (modularGeometricStep p s b).2)=
      monoidBinaryStep (geometricCast p s.1,geometricCast p s.2) b := by
  cases b with
  | false=>
    change (geometricCast p (s.1.1%max 2 p,s.1.2%max 2 p),geometricCast p (geometricCompose p s.2 s.2))=
      (geometricCast p s.1,geometricCast p s.2*geometricCast p s.2)
    rw [geometricCompose_cast]
    simp only [geometricCast,ZMod.natCast_mod]
  | true=>
    change (geometricCast p (geometricCompose p s.1 s.2),geometricCast p (geometricCompose p s.2 s.2))=
      (geometricCast p s.1*geometricCast p s.2,geometricCast p s.2*geometricCast p s.2)
    rw [geometricCompose_cast,geometricCompose_cast]
lemma modularGeometricFold_cast (p : ℕ) (w : List Bool) (s : GeometricState) :
    geometricCast p (w.foldl (modularGeometricStep p) s).1=
      geometricCast p s.1*(geometricCast p s.2)^(ofBits w) := by
  have hh : (geometricCast p (w.foldl (modularGeometricStep p) s).1,
      geometricCast p (w.foldl (modularGeometricStep p) s).2)=
      w.foldl monoidBinaryStep (geometricCast p s.1,geometricCast p s.2) := by
    induction w generalizing s with
    | nil=>rfl
    | cons b w ih=>
      rw [List.foldl_cons,List.foldl_cons,ih,modularGeometricStep_cast]
  have hv := congrArg Prod.fst hh
  rw [monoidBinaryFold_value] at hv
  exact hv
lemma modularGeometricStep_bound (p : ℕ) (s : GeometricState) (b : Bool) :
    (modularGeometricStep p s b).1.1 < max 2 p ∧ (modularGeometricStep p s b).1.2 < max 2 p ∧
    (modularGeometricStep p s b).2.1 < max 2 p ∧ (modularGeometricStep p s b).2.2 < max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  cases b <;> exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
lemma modularGeometricFold_bound (p : ℕ) (w : List Bool) (s : GeometricState)
    (hs : s.1.1 < max 2 p ∧ s.1.2 < max 2 p ∧ s.2.1 < max 2 p ∧ s.2.2 < max 2 p) :
    (w.foldl (modularGeometricStep p) s).1.1 < max 2 p ∧
    (w.foldl (modularGeometricStep p) s).1.2 < max 2 p ∧
    (w.foldl (modularGeometricStep p) s).2.1 < max 2 p ∧
    (w.foldl (modularGeometricStep p) s).2.2 < max 2 p := by
  induction w generalizing s with
  | nil=>exact hs
  | cons b w ih=>exact ih _ (modularGeometricStep_bound p s b)
lemma modularGeometricSum_correct (B N p : ℕ) :
    modularGeometricSum B N p=(∑ i ∈ Finset.range N,B^i)%max 2 p := by
  have hv := modularGeometricFold_cast p N.bits ((1%max 2 p,0),(B%max 2 p,1%max 2 p))
  simp only [geometricCast,ZMod.natCast_mod,Nat.cast_one,Nat.cast_zero,ofBits,Nat.foldr_bit_bits] at hv
  change geometricCast p _=(1 : AffineBlock (ZMod (max 2 p)))*(⟨(B : ZMod (max 2 p)),1⟩ : AffineBlock (ZMod (max 2 p)))^N at hv
  rw [one_mul,AffineBlock.pow_block] at hv
  have hVal := congrArg AffineBlock.offset hv
  change (modularGeometricSum B N p : ZMod (max 2 p))=∑ i ∈ Finset.range N,(B : ZMod (max 2 p))^i at hVal
  have hMod : modularGeometricSum B N p%max 2 p=(∑ i ∈ Finset.range N,B^i)%max 2 p :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa only [Nat.cast_sum,Nat.cast_pow] using hVal)
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  have hb := (modularGeometricFold_bound p N.bits ((1%max 2 p,0),(B%max 2 p,1%max 2 p))
    ⟨Nat.mod_lt _ hp,hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩).2.1
  change modularGeometricSum B N p < max 2 p at hb
  rwa [Nat.mod_eq_of_lt hb] at hMod
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def fastGeometricRemainder (B N p : ℕ) : ℕ :=
  let m := max 2 p
  if B=0 then (if N=0 then 0 else 1)%m
  else if B=1 then N%m
  else
    let d := B-1
    let r := (modularPower B N (m*d)+(B-2))%(m*d)
    ((r/d)+m-1)%m
lemma geometric_quotient_identity (B N : ℕ) (hB : 2 ≤ B) :
    B^N+(B-2)=(B-1)*((∑ i ∈ Finset.range N,B^i)+1) := by
  induction N with
  | zero=>simp;omega
  | succ N ih=>
    rw [pow_succ,Finset.sum_range_succ]
    have h1 : B-1+1=B := by omega
    have hMul := congrArg (fun t : ℕ=>B^N*t) h1
    simp only [Nat.mul_add,Nat.mul_one] at hMul
    calc
      _ = B^N*(B-1)+(B^N+(B-2)) := by omega
      _ = B^N*(B-1)+(B-1)*((∑ i ∈ Finset.range N,B^i)+1) := by rw [ih]
      _ = _ := by ring
lemma remainder_predecessor (S m : ℕ) (hm : 0 < m) :
    (((S+1)%m)+m-1)%m=S%m := by
  by_cases hm1 : m=1
  · subst m;simp
  have hOne : 1%m=1 := Nat.mod_eq_of_lt (by omega)
  have h := Nat.add_mod S 1 m
  have hb := Nat.mod_lt S hm
  by_cases h0 : S%m+1 < m
  · have h1 : 1%m=1 := Nat.mod_eq_of_lt (by omega)
    have hq : (S+1)%m=S%m+1 := by rw [h,h1,Nat.mod_eq_of_lt h0]
    rw [hq,show S%m+1+m-1=S%m+m by omega,Nat.add_mod_right,Nat.mod_mod]
  · have hq : (S+1)%m=0 := by
      have he : S%m+1=m := by omega
      rw [Nat.add_mod,hOne,he,Nat.mod_self]
    rw [hq,zero_add,Nat.mod_eq_of_lt (by omega : m-1 < m)]
    omega
lemma fastGeometricRemainder_correct (B N p : ℕ) :
    fastGeometricRemainder B N p=(∑ i ∈ Finset.range N,B^i)%max 2 p := by
  have hm : 0 < max 2 p := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  by_cases h0 : B=0
  · subst B
    unfold fastGeometricRemainder
    simp only [ite_true]
    cases N with
    | zero=>rfl
    | succ N=>simp [Finset.sum_range_succ']
  by_cases h1 : B=1
  · subst B;simp [fastGeometricRemainder]
  have hB : 2 ≤ B := by omega
  let m := max 2 p
  let d := B-1
  have hd : 0 < d := by dsimp [d];omega
  have hmd : 2 ≤ m*d := by
    have hm2 : 2 ≤ m := le_max_left _ _
    nlinarith
  unfold fastGeometricRemainder
  rw [if_neg h0,if_neg h1]
  dsimp only
  rw [modularPower_eq_pow_mod,max_eq_right hmd]
  rw [Nat.mod_add_mod,geometric_quotient_identity B N hB]
  change ((((d*((∑ i ∈ Finset.range N,B^i)+1))%(m*d))/d)+m-1)%m=_
  rw [Nat.mul_comm m d,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ hd]
  exact remainder_predecessor _ _ hm
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_fastGeometricRemainder :
    ComputableTidilyInPolyTime (fun q : ℕ × (ℕ × ℕ)=>fastGeometricRemainder q.2.1 q.2.2 q.1)
      (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hm := native_power_modulus.comp hi.fst'
  have hB := hi.snd'.fst'
  have hN := hi.snd'.snd'
  have hd := binary_sub' hB (const 1)
  have hM := binary_mul' hm hd
  have hpower := native_modularPower.comp (hM.prod (hB.prod hN))
  have hr := binary_mod' (binary_add' hpower (binary_sub' hB (const 2))) hM
  have hq := binary_div' hr hd
  have hgeneral := binary_mod' (binary_sub' (binary_add' hq hm) (const 1)) hm
  have hzero := binary_mod' (ite_decide (decide_eq' hN (const 0)) (const 0) (const 1)) hm
  have hone := binary_mod' hN hm
  exact (ite_decide (decide_eq' hB (const 0)) hzero
    (ite_decide (decide_eq' hB (const 1)) hone hgeneral)).of_enc_eq (fun _=>rfl)

lemma native_modularGeometricSum :
    ComputableTidilyInPolyTime (fun q : ℕ × (ℕ × ℕ)=>modularGeometricSum q.2.1 q.2.2 q.1)
      (encPair encNat (encPair encNat encNat)) encNat := by
  apply native_fastGeometricRemainder.of_enc_eq
  intro q
  rw [modularGeometricSum_correct,fastGeometricRemainder_correct]
end APSCounting893.Main
end Component_20

section Component_21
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
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

abbrev KroneckerResidueContext := Word × (ℕ × (ℕ × (ℕ × ℕ)))
abbrev encKroneckerResidueContext : KroneckerResidueContext ↪ Word :=
  encPair encBits (encPair encNat (encPair encNat (encPair encNat encNat)))
def kroneckerPowerArguments (q : KroneckerResidueContext) : Word × (ℕ × ℕ) :=
  (q.1,(q.2.1,q.2.2.2.1))
lemma native_kroneckerPowerArguments : ComputableTidilyInPolyTime kroneckerPowerArguments
    encKroneckerResidueContext (encPair encBits (encPair encNat encNat)) := by
  have hi := id' (encIn:=encKroneckerResidueContext)
  exact hi.fst'.prod (hi.snd'.fst'.prod hi.snd'.snd'.snd'.fst')
def kroneckerPackedExponent (q : KroneckerResidueContext) : ℕ :=
  q.2.2.1*boundedKroneckerPower (kroneckerPowerArguments q)
lemma native_kroneckerPackedExponent : ComputableTidilyInPolyTime kroneckerPackedExponent
    encKroneckerResidueContext encNat := by
  have hw := (id' (encIn:=encKroneckerResidueContext)).snd'.snd'.fst'
  exact binary_mul' hw (native_boundedKroneckerPower.comp native_kroneckerPowerArguments)
def kroneckerModularArguments (q : KroneckerResidueContext) : ℕ × (ℕ × ℕ) :=
  (q.2.2.2.2,(2,kroneckerPackedExponent q))
lemma native_kroneckerModularArguments : ComputableTidilyInPolyTime kroneckerModularArguments
    encKroneckerResidueContext (encPair encNat (encPair encNat encNat)) := by
  have hp := (id' (encIn:=encKroneckerResidueContext)).snd'.snd'.snd'.snd'
  have hTwo : ComputableTidilyInPolyTime (fun _ : KroneckerResidueContext=>(2 : ℕ))
      encKroneckerResidueContext encNat := const 2
  exact hp.prod (hTwo.prod native_kroneckerPackedExponent)
/-- Context word, radix, block width, variable index, modulus. -/
def kroneckerPowerResidue (q : KroneckerResidueContext) : ℕ :=
  modularPower 2 (kroneckerPackedExponent q) q.2.2.2.2
lemma native_kroneckerPowerResidue : ComputableTidilyInPolyTime kroneckerPowerResidue
    encKroneckerResidueContext encNat :=
  (native_modularPower.comp native_kroneckerModularArguments).of_enc_eq (fun _=>rfl)
lemma kroneckerPowerResidue_correct (x : Word) (B W i p : ℕ) (hi : i ≤ x.length) :
    kroneckerPowerResidue (x,(B,(W,(i,p))))=2^(W*B^i)%max 2 p := by
  unfold kroneckerPowerResidue kroneckerPackedExponent kroneckerPowerArguments
  rw [boundedKroneckerPower_of_le x B i hi,modularPower_eq_pow_mod]
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

abbrev KroneckerContext := Word × (ℕ × (ℕ × (ℕ × ℕ)))
def encKroneckerContext : KroneckerContext ↪ Word :=
  encPair encBits (encPair encNat (encPair encNat (encPair encNat encNat)))
/-- Input word, variable count, radix, coefficient block width, modulus. -/
def kroneckerResidueAssignment (q : KroneckerContext) : RawAssignment :=
  (List.range (min q.2.1 q.1.length)).map (fun i=>(i,(false,
    kroneckerPowerResidue (q.1,(q.2.2.1,(q.2.2.2.1,(i,q.2.2.2.2)))))))
lemma native_kroneckerResidueAssignment :
    ComputableTidilyInPolyTime kroneckerResidueAssignment encKroneckerContext encRawAssignment := by
  have hi := id' (encIn:=encKroneckerContext)
  have hLen := length_bits.comp hi.fst'
  have hCount := (ComputableInPolyTime.binary_min_unary' hLen.computableInPolyTime hi.snd'.fst'.computableInPolyTime).tidy
  have hRange : ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
    have hh := (map unary_to_binary).comp range
    exact hh.of_enc_eq (fun n=>by congr 1;exact (List.map_id (List.range n)).symm)
  have hList := hRange.comp hCount
  have hs := fst encKroneckerContext encNat
  have hI := snd encKroneckerContext encNat
  have hInput := hs.fst'.prod (hs.snd'.snd'.fst'.prod
    (hs.snd'.snd'.snd'.fst'.prod (hI.prod hs.snd'.snd'.snd'.snd')))
  have hValue := native_kroneckerPowerResidue.comp hInput
  have hFalse : ComputableTidilyInPolyTime (fun _ : KroneckerContext × ℕ=>false)
      (encPair encKroneckerContext encNat) encBool := const false
  have hBody := hI.prod (hFalse.prod hValue)
  have hh := mapWithInput (f:=fun (q : KroneckerContext) (i : ℕ)=>(i,(false,
    kroneckerPowerResidue (q.1,(q.2.2.1,(q.2.2.2.1,(i,q.2.2.2.2))))))) hList hBody
  exact hh.of_enc_eq (fun q=>by simp only [kroneckerResidueAssignment,Function.comp_apply,min_comm];rfl)
end APSCounting893.Main
end Component_23

section Component_24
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
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_28

section Component_29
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
end Component_29

section Component_30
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
end Component_30

section Component_31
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
end Component_31

section Component_32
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
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueCircuitOutput : ComputableTidilyInPolyTime
    (fun q : (GateParameters × List RawGate) × ℕ => residueCircuitOutput q.1.1 q.1.2 q.2)
    (encPair (encPair encGateParameters (encList encRawGate)) encNat) encResidueFraction := by
  have hi := id' (encIn:=encPair (encPair encGateParameters (encList encRawGate)) encNat)
  have hvalues := native_residueCircuitValues.comp hi.fst'
  have hlist := optionGetDWithInput hvalues (const [])
  have hget := native_getElem_binary encResidueFraction _ _ _ ((0,0),(1,0)) hlist hi.snd'
  have hmod := native_safeModulus.comp hi.fst'.fst'.fst'
  have hone := binary_mod' (const 1) hmod
  have hdefault : ComputableTidilyInPolyTime
      (fun q : (GateParameters × List RawGate) × ℕ => ((0,0),(1%safeModulus q.1.1.1,0)))
      (encPair (encPair encGateParameters (encList encRawGate)) encNat) encResidueFraction :=
    ((const 0).prod (const 0)).prod (hone.prod (const 0))
  exact optionGetDWithInput hget hdefault

lemma native_residueDerivativePair : ComputableTidilyInPolyTime
    (fun q : ℕ × ResidueFraction => residueDerivativePair q.1 q.2)
    (encPair encNat encResidueFraction) (encPair encNat encNat) := by
  unfold residueDerivativePair modSub modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_33

section Component_34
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
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_sanitizedRawGate : ComputableTidilyInPolyTime sanitizedRawGate encRawGate encRawGate := by
  have hi:=id' (encIn:=encRawGate)
  exact (ite_decide (binary_le' hi.fst' (const 3)) hi
    ((const 4).prod hi.snd')).of_enc_eq (fun _=>rfl)
abbrev KroneckerCircuitContext := KroneckerContext × (List RawGate × ℕ)
def encKroneckerCircuitContext : KroneckerCircuitContext ↪ Word :=
  encPair encKroneckerContext (encPair (encList encRawGate) encNat)
def kroneckerCircuitResidue (q : KroneckerCircuitContext) : ResidueFraction :=
  residueCircuitOutput (max 2 q.1.2.2.2.2,(kroneckerResidueAssignment q.1,0))
    (q.2.1.map sanitizedRawGate) q.2.2
lemma native_kroneckerCircuitResidue :
    ComputableTidilyInPolyTime kroneckerCircuitResidue encKroneckerCircuitContext encResidueFraction := by
  have hi:=id' (encIn:=encKroneckerCircuitContext)
  have hp:=hi.fst'.snd'.snd'.snd'.snd'
  have hm:=native_power_modulus.comp hp
  have ha:=native_kroneckerResidueAssignment.comp hi.fst'
  have hz : ComputableTidilyInPolyTime (fun _ : KroneckerCircuitContext=>(0 : ℕ))
      encKroneckerCircuitContext encNat := const 0
  have hpar:=hm.prod (ha.prod hz)
  have hgs:=(map native_sanitizedRawGate).comp hi.snd'.fst'
  exact (native_residueCircuitOutput.comp ((hpar.prod hgs).prod hi.snd'.snd')).of_enc_eq (fun _=>rfl)
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
lemma geometricSum_mod_base (B N p : ℕ) :
    (∑ i ∈ Finset.range N,(B%p)^i)%p=(∑ i ∈ Finset.range N,B^i)%p := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [Nat.add_mod,ih,←Nat.pow_mod]
    exact (Nat.add_mod _ _ _).symm
lemma fastGeometricRemainder_reduce_base (B N p : ℕ) :
    fastGeometricRemainder (B%max 2 p) N p=fastGeometricRemainder B N p := by
  rw [fastGeometricRemainder_correct,fastGeometricRemainder_correct,geometricSum_mod_base]
end APSCounting893.Main
end Component_36

section Component_37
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
end Component_37

section Component_38
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev OffsetPackingContext := ℕ × (ℕ × (ℕ × ℕ))
def encOffsetPackingContext : OffsetPackingContext ↪ Word :=
  encPair encNat (encPair encNat (encPair encNat encNat))
def offsetPackedResidue (q : OffsetPackingContext) : ℕ :=
  let m:=max 2 q.1
  let b:=modularPower 2 q.2.1 q.1
  let h:=modularPower 2 (q.2.1-1) q.1
  modAdd m q.2.2.2 (modMul m h (fastGeometricRemainder b q.2.2.1 q.1))
lemma native_offsetPackedResidue :
    ComputableTidilyInPolyTime offsetPackedResidue encOffsetPackingContext encNat := by
  have hi:=id' (encIn:=encOffsetPackingContext)
  have hp:=hi.fst'
  have hW:=hi.snd'.fst'
  have hN:=hi.snd'.snd'.fst'
  have hv:=hi.snd'.snd'.snd'
  have hm:=native_power_modulus.comp hp
  have hTwo : ComputableTidilyInPolyTime (fun _ : OffsetPackingContext=>(2 : ℕ))
      encOffsetPackingContext encNat := const 2
  have hb:=native_modularPower.comp (hp.prod (hTwo.prod hW))
  have hh:=native_modularPower.comp (hp.prod (hTwo.prod (binary_sub' hW (const 1))))
  have hsum:=native_fastGeometricRemainder.comp (hp.prod (hb.prod hN))
  have hmul:=native_modMul.comp (hm.prod (hh.prod hsum))
  exact (native_modAdd.comp (hm.prod (hv.prod hmul))).of_enc_eq (fun _=>rfl)
lemma offsetPackedResidue_cast (p W N v : ℕ) :
    (offsetPackedResidue (p,(W,(N,v))) : ZMod (max 2 p))=
      (v : ZMod (max 2 p))+(2 : ZMod (max 2 p))^(W-1)*
        ∑ i ∈ Finset.range N,((2 : ZMod (max 2 p))^W)^i := by
  unfold offsetPackedResidue
  rw [modAdd_cast,modMul_cast,modularPower_eq_pow_mod,modularPower_eq_pow_mod,
    fastGeometricRemainder_reduce_base,fastGeometricRemainder_correct]
  simp [ZMod.natCast_mod,Nat.cast_sum,Nat.cast_pow]
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev KroneckerPackedContext := KroneckerCircuitContext × ℕ
def encKroneckerPackedContext : KroneckerPackedContext ↪ Word :=
  encPair encKroneckerCircuitContext encNat
def kroneckerPackedResidue (q : KroneckerPackedContext) : ℕ :=
  offsetPackedResidue (q.1.1.2.2.2.2,(q.1.1.2.2.2.1,(q.2,(kroneckerCircuitResidue q.1).1.1)))
lemma native_kroneckerPackedResidue :
    ComputableTidilyInPolyTime kroneckerPackedResidue encKroneckerPackedContext encNat := by
  have hi:=id' (encIn:=encKroneckerPackedContext)
  have hp:=hi.fst'.fst'.snd'.snd'.snd'.snd'
  have hW:=hi.fst'.fst'.snd'.snd'.snd'.fst'
  have hValue:=(native_kroneckerCircuitResidue.comp hi.fst').fst'.fst'
  exact (native_offsetPackedResidue.comp (hp.prod (hW.prod (hi.snd'.prod hValue)))).of_enc_eq (fun _=>rfl)
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodedPolynomialSource : ComputableTidilyInPolyTime decodedPolynomialSource encBits
    (encPair encRawCircuit encBits) :=
  optionGetDWithInput native_decodeRawCircuit (const ((0,([],[])),[]))
lemma native_decodedPolynomialGates : ComputableTidilyInPolyTime decodedPolynomialGates encBits
    (encList encRawGate) := native_decodedPolynomialSource.fst'.snd'.fst'
lemma native_decodedPolynomialWire : ComputableTidilyInPolyTime decodedPolynomialWire encBits encNat :=
  bitsToNat.comp native_decodedPolynomialSource.snd'

lemma native_kroneckerPackingRadix : ComputableTidilyInPolyTime kroneckerPackingRadix encBits encNat := by
  have hs:=(ComputableTidilyInPolyTime.length encRawGate).comp native_decodedPolynomialGates
  exact binary_add' (binary_pow' (const 2) hs) (const 1)
lemma native_kroneckerPackingWidth : ComputableTidilyInPolyTime kroneckerPackingWidth encBits encNat := by
  have hs:=(ComputableTidilyInPolyTime.length encRawGate).comp native_decodedPolynomialGates
  have hl:=unary_to_binary.comp ((encoding_length (encList encRawGate)).comp native_decodedPolynomialGates)
  exact binary_add' (binary_mul' (binary_add' hl (const 1)) (binary_pow' (const 2) hs)) (const 2)
lemma native_kroneckerPackingCount : ComputableTidilyInPolyTime kroneckerPackingCount encBits encNat :=
  binary_pow' native_kroneckerPackingRadix length_bits
lemma native_kroneckerPackingBound : ComputableTidilyInPolyTime
    (fun x : Word=>kroneckerPackingWidth x*kroneckerPackingCount x) encBits encNat :=
  binary_mul' native_kroneckerPackingWidth native_kroneckerPackingCount
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma rawCoefficientScalar_bits_bound (gates : List RawGate) (g : RawGate) (hg : g ∈ gates) :
    g.2.1.bits.length ≤ rawCoefficientEncodingSize gates ∧
      g.2.2.1.bits.length ≤ rawCoefficientEncodingSize gates := by
  have hList:=length_le_encList_of_mem encRawGate hg
  have hBody:=length_le_encPair_right encNat (encPair encNat (encPair encNat encBool)) g
  have hNum:=length_le_encPair_left encNat (encPair encNat encBool) g.2
  have hTail:=length_le_encPair_right encNat (encPair encNat encBool) g.2
  have hDen:=length_le_encPair_left encNat encBool g.2.2
  constructor
  · exact (show g.2.1.bits.length ≤ (encRawGate g).length from hNum.trans hBody).trans hList
  · exact (show g.2.2.1.bits.length ≤ (encRawGate g).length from
      hDen.trans (hTail.trans hBody)).trans hList
lemma rawCoefficientScalar_bound (gates : List RawGate) :
    ∀ g ∈ gates,g.1=1 → g.2.1 ≤ 2^rawCoefficientEncodingSize gates ∧
      g.2.2.1 ≤ 2^rawCoefficientEncodingSize gates := by
  intro g hg _
  obtain ⟨hn,hd⟩:=rawCoefficientScalar_bits_bound gates g hg
  exact ⟨(Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hn)).le,
    (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hd)).le⟩
end APSCounting893.Main
end Component_41

section Component_42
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
end Component_42

section Component_43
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
end Component_43

section Component_44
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
end Component_44

section Component_45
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
end Component_45

section Component_46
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
end Component_46

section Component_47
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
end Component_47

section Component_48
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
end Component_48

section Component_49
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
end Component_49

section Component_50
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
end Component_50

section Component_51
set_option autoImplicit false
namespace APSCounting893.Main

lemma integerPolynomialMass_eq_sum {σ : Type} (p : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : p.support⊆s) : integerPolynomialMass p=∑ e ∈ s,(p.coeff e).natAbs := by
  classical
  apply Finset.sum_subset hs
  intro e he hnot
  rw [MvPolynomial.notMem_support_iff.mp hnot]
  rfl
lemma integerPolynomialMass_add {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p+q) ≤ integerPolynomialMass p+integerPolynomialMass q := by
  classical
  let s := p.support∪q.support
  rw [integerPolynomialMass_eq_sum (p+q) s MvPolynomial.support_add,
    integerPolynomialMass_eq_sum p s Finset.subset_union_left,
    integerPolynomialMass_eq_sum q s Finset.subset_union_right,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _
lemma integerPolynomialMass_zero {σ : Type} : integerPolynomialMass (0 : MvPolynomial σ ℤ)=0 := by
  simp [integerPolynomialMass]
lemma integerPolynomialMass_neg {σ : Type} (p : MvPolynomial σ ℤ) :
    integerPolynomialMass (-p)=integerPolynomialMass p := by
  classical
  simp [integerPolynomialMass,MvPolynomial.support_neg]
lemma integerPolynomialMass_sub {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p-q) ≤ integerPolynomialMass p+integerPolynomialMass q := by
  simpa only [sub_eq_add_neg,integerPolynomialMass_neg] using integerPolynomialMass_add p (-q)
lemma integerPolynomialMass_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integerPolynomialMass (∑ i ∈ s,f i) ≤ ∑ i ∈ s,integerPolynomialMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerPolynomialMass_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (integerPolynomialMass_add _ _).trans (Nat.add_le_add_left ih _)
lemma integerPolynomialMass_monomial {σ : Type} (e : σ →₀ ℕ) (a : ℤ) :
    integerPolynomialMass (MvPolynomial.monomial e a)=a.natAbs := by
  classical
  by_cases ha : a=0
  · simp [ha,integerPolynomialMass_zero]
  · simp [integerPolynomialMass,MvPolynomial.support_monomial,ha]
lemma integerPolynomialMass_mul {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p*q) ≤ integerPolynomialMass p*integerPolynomialMass q := by
  classical
  have he : p*q=∑ e ∈ p.support,∑ f ∈ q.support,
      MvPolynomial.monomial (e+f) (p.coeff e*q.coeff f) := by
    conv_lhs => rw [p.as_sum,q.as_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul]
    rw [Finset.sum_comm]
  rw [he]
  apply (integerPolynomialMass_sum _ _).trans
  calc
    _  ≤  ∑ e ∈ p.support,∑ f ∈ q.support,(p.coeff e).natAbs*(q.coeff f).natAbs := by
      apply Finset.sum_le_sum
      intro e he
      simpa only [integerPolynomialMass_monomial,Int.natAbs_mul] using
        integerPolynomialMass_sum q.support (fun f=>MvPolynomial.monomial (e+f) (p.coeff e*q.coeff f))
    _ = integerPolynomialMass p*integerPolynomialMass q := by
      simp only [integerPolynomialMass,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
lemma integerPolynomial_coeff_le_mass {σ : Type} (p : MvPolynomial σ ℤ) (e : σ →₀ ℕ) :
    (p.coeff e).natAbs ≤ integerPolynomialMass p := by
  classical
  by_cases he : e∈p.support
  · unfold integerPolynomialMass
    exact Finset.single_le_sum (f:=fun i=>(p.coeff i).natAbs) (fun i hi=>Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]
    exact Nat.zero_le _
end APSCounting893.Main
end Component_51

section Component_52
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
end Component_52

section Component_53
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
end Component_53

section Component_54
set_option autoImplicit false
namespace APSCounting893.Main
namespace IntegerPolynomialPair

lemma coefficientMass_add {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.add q).coefficientMass ≤ 2*p.coefficientMass*q.coefficientMass := by
  have hp1 := le_max_left (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hp2 := le_max_right (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hq1 := le_max_left (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  have hq2 := le_max_right (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  change max (integerPolynomialMass (p.1*q.2+q.1*p.2)) (integerPolynomialMass (p.2*q.2)) ≤ _
  have hn := (integerPolynomialMass_add (p.1*q.2) (q.1*p.2)).trans
    (Nat.add_le_add (integerPolynomialMass_mul p.1 q.2) (integerPolynomialMass_mul q.1 p.2))
  apply max_le
  · apply hn.trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · apply (integerPolynomialMass_mul p.2 q.2).trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp2 hq2]
lemma coefficientMass_sub {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.sub q).coefficientMass ≤ 2*p.coefficientMass*q.coefficientMass := by
  have hp1 := le_max_left (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hp2 := le_max_right (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hq1 := le_max_left (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  have hq2 := le_max_right (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  change max (integerPolynomialMass (p.1*q.2-q.1*p.2)) (integerPolynomialMass (p.2*q.2)) ≤ _
  have hn := (integerPolynomialMass_sub (p.1*q.2) (q.1*p.2)).trans
    (Nat.add_le_add (integerPolynomialMass_mul p.1 q.2) (integerPolynomialMass_mul q.1 p.2))
  apply max_le
  · apply hn.trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · apply (integerPolynomialMass_mul p.2 q.2).trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp2 hq2]
lemma coefficientMass_mul {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.mul q).coefficientMass ≤ p.coefficientMass*q.coefficientMass := by
  change max (integerPolynomialMass (p.1*q.1)) (integerPolynomialMass (p.2*q.2)) ≤ _
  apply max_le
  · exact (integerPolynomialMass_mul p.1 q.1).trans
      (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
  · exact (integerPolynomialMass_mul p.2 q.2).trans
      (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
lemma coefficientMass_div {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.div q).coefficientMass ≤ p.coefficientMass*q.coefficientMass := by
  change max (integerPolynomialMass (p.1*q.2)) (integerPolynomialMass (p.2*q.1)) ≤ _
  apply max_le
  · exact (integerPolynomialMass_mul p.1 q.2).trans
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
  · exact (integerPolynomialMass_mul p.2 q.1).trans
      (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
end IntegerPolynomialPair

lemma integerPolynomialMass_C {σ : Type} (z : ℤ) :
    integerPolynomialMass (MvPolynomial.C z : MvPolynomial σ ℤ)=z.natAbs := by
  exact integerPolynomialMass_monomial 0 z
lemma integerPolynomialMass_one {σ : Type} : integerPolynomialMass (1 : MvPolynomial σ ℤ)=1 := by
  simpa only [map_one,Int.natAbs_one] using (integerPolynomialMass_C (σ:=σ) 1)
lemma integerPolynomialMass_X {σ : Type} (i : σ) :
    integerPolynomialMass (MvPolynomial.X i : MvPolynomial σ ℤ)=1 := by
  exact integerPolynomialMass_monomial (Finsupp.single i 1) 1
end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma coefficientMass_variablePair {n : ℕ} (i : Fin n) :
    IntegerPolynomialPair.coefficientMass ((MvPolynomial.X i,1) : IntegerPolynomialPair n)=1 := by
  change max (integerPolynomialMass (MvPolynomial.X i)) (integerPolynomialMass 1)=1
  rw [integerPolynomialMass_X,integerPolynomialMass_one,max_self]
lemma coefficientMass_zeroPair {n : ℕ} :
    IntegerPolynomialPair.coefficientMass ((0,1) : IntegerPolynomialPair n)=1 := by
  change max (integerPolynomialMass 0) (integerPolynomialMass 1)=1
  rw [integerPolynomialMass_zero,integerPolynomialMass_one]
  rfl
lemma coefficientMass_constantPair {n : ℕ} (z : ℤ) (d : ℕ) :
    IntegerPolynomialPair.coefficientMass ((MvPolynomial.C z,MvPolynomial.C (d : ℤ)) : IntegerPolynomialPair n)=max z.natAbs d := by
  change max (integerPolynomialMass (MvPolynomial.C z)) (integerPolynomialMass (MvPolynomial.C (d : ℤ)))=_
  rw [integerPolynomialMass_C,integerPolynomialMass_C,Int.natAbs_natCast]
end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma signedNatValue_natAbs (b : Bool) (v : ℕ) : (signedNatValue (b,v)).natAbs=v := by
  cases b <;> simp [signedNatValue]
lemma rawPolynomialGateValue_mass_bound (L : ℕ) (prior : List (IntegerPolynomialPair L))
    (H M : ℕ) (hH : 1 ≤ H) (hHM : H ≤ M) (g : RawGate)
    (hConst : g.1=1 → g.2.1 ≤ H ∧ g.2.2.1 ≤ H)
    (hPrior : ∀ p ∈ prior,p.coefficientMass ≤ M)
    (p : IntegerPolynomialPair L) (hp : rawPolynomialGateValue L prior g=some p) :
    p.coefficientMass ≤ 2*M*M := by
  have hM : 1 ≤ M := hH.trans hHM
  by_cases h0 : g.1=0
  · unfold rawPolynomialGateValue at hp
    rw [if_pos h0] at hp
    split_ifs at hp with hVar
    · have he := Option.some.inj hp
      subst p
      rw [coefficientMass_variablePair]
      nlinarith
    · have he := Option.some.inj hp
      subst p
      rw [coefficientMass_zeroPair]
      nlinarith
  by_cases h1 : g.1=1
  · unfold rawPolynomialGateValue at hp
    rw [if_neg h0,if_pos h1] at hp
    have he := Option.some.inj hp
    subst p
    rw [coefficientMass_constantPair,signedNatValue_natAbs]
    apply (max_le (hConst h1).1 (hConst h1).2).trans
    nlinarith
  unfold rawPolynomialGateValue at hp
  rw [if_neg h0,if_neg h1] at hp
  cases ha : prior[g.2.1]? <;> cases hb : prior[g.2.2.1]? <;> simp only [ha,hb,Option.bind_none,Option.bind_some] at hp
  all_goals try contradiction
  rename_i a b
  have hA := hPrior a (List.mem_of_getElem? ha)
  have hB := hPrior b (List.mem_of_getElem? hb)
  split_ifs at hp with h2 h3
  · have he := Option.some.inj hp
    subst p
    exact (IntegerPolynomialPair.coefficientMass_add a b).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) hB)
  · have he := Option.some.inj hp
    subst p
    exact (IntegerPolynomialPair.coefficientMass_sub a b).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) hB)
  · have he := Option.some.inj hp
    subst p
    exact (IntegerPolynomialPair.coefficientMass_mul a b).trans
      ((Nat.mul_le_mul hA hB).trans (Nat.mul_le_mul_right _ (by omega)))
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rawPolynomialCircuitValues_mass_bound (L : ℕ) (gates : List RawGate)
    (H : ℕ) (hH : 1 ≤ H)
    (hconst : ∀ g ∈ gates,g.1=1 → g.2.1 ≤ H ∧ g.2.2.1 ≤ H)
    (ps : List (IntegerPolynomialPair L)) (hps : rawPolynomialCircuitValues L gates=some ps) :
    ∀ p ∈ ps,p.coefficientMass ≤ (2*H)^(2^gates.length) := by
  let step := fun (acc : Option (List (IntegerPolynomialPair L))) (g : RawGate) => do
    let prior ← acc
    let p ← rawPolynomialGateValue L prior g
    return prior++[p]
  have hnone (gs : List (RawGate)) : gs.foldl step none=none := by
    induction gs with
    | nil => rfl
    | cons g gs ih => exact ih
  have hfold (gs : List (RawGate))
      (hcs : ∀ g ∈ gs,g.1=1 → g.2.1 ≤ H ∧ g.2.2.1 ≤ H)
      (prior : List (IntegerPolynomialPair L)) (M : ℕ) (hHM : H ≤ M)
      (hprior : ∀ p ∈ prior,p.coefficientMass ≤ M) (out : List (IntegerPolynomialPair L))
      (hout : gs.foldl step (some prior)=some out) :
      ∀ p ∈ out,p.coefficientMass ≤ (2*M)^(2^gs.length) := by
    induction gs generalizing prior M out with
    | nil =>
      have he : prior=out := Option.some.inj hout
      subst out
      intro p hp
      simpa only [List.length_nil,pow_zero,pow_one] using (hprior p hp).trans (by omega : M ≤ 2*M)
    | cons g gs ih =>
      rw [List.foldl_cons] at hout
      change gs.foldl step ((rawPolynomialGateValue L prior g).bind (fun p => some (prior++[p])))=some out at hout
      cases hg : rawPolynomialGateValue L prior g with
      | none => simp only [hg,Option.bind_none,hnone] at hout;cases hout
      | some q =>
        have hqd:=rawPolynomialGateValue_mass_bound L prior H M hH hHM g (hcs g (by simp)) hprior q hg
        have hM : 1 ≤ M := hH.trans hHM
        have hM' : M ≤ 2*M*M := by nlinarith
        have hnew : ∀ p ∈ prior++[q],p.coefficientMass ≤ 2*M*M := by
          intro p hp
          rcases List.mem_append.mp hp with hp|hp
          · exact (hprior p hp).trans hM'
          · have he : p=q := by simpa using hp
            simpa only [he] using hqd
        have hh : gs.foldl step (some (prior++[q]))=some out := by simpa only [hg,Option.bind_some] using hout
        intro p hp
        have hb:=ih (fun g hg => hcs g (by simp [hg])) (prior++[q]) (2*M*M)
          (hHM.trans hM') hnew out hh p hp
        have he : (2*(2*M*M))^(2^gs.length)=(2*M)^(2^(g::gs).length) := by
          rw [show 2*(2*M*M)=(2*M)^2 by ring,←pow_mul]
          simp [pow_succ,Nat.mul_comm]
        rwa [he] at hb
  exact hfold gates hconst [] H le_rfl (by simp) ps hps

end APSCounting893.Main
end Component_57

section Component_58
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
end Component_58

section Component_59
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
end Component_59

section Component_60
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
end Component_60

section Component_61
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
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
lemma rawPolynomialCircuitOutput_mass_bound (L : ℕ) (gates : List RawGate) (wire H : ℕ)
    (hH : 1 ≤ H) (hConst : ∀ g ∈ gates,g.1=1 → g.2.1 ≤ H ∧ g.2.2.1 ≤ H) :
    (rawPolynomialCircuitOutput L gates wire).coefficientMass ≤ (2*H)^(2^gates.length) := by
  have hBound : 1 ≤ (2*H)^(2^gates.length) := by
    exact Nat.succ_le_of_lt (pow_pos (by omega : 0 < 2*H) _)
  unfold rawPolynomialCircuitOutput
  cases hv : rawPolynomialCircuitValues L gates with
  | none=>simpa only [Option.getD_none,List.getElem?_nil,coefficientMass_zeroPair] using hBound
  | some ps=>
    simp only [Option.getD_some]
    cases hp : ps[wire]? with
    | none=>simpa only [Option.getD_none,coefficientMass_zeroPair] using hBound
    | some p=>
      simp only [Option.getD_some]
      exact rawPolynomialCircuitValues_mass_bound L gates H hH hConst ps hv p (List.mem_of_getElem? hp)
end APSCounting893.Main
end Component_61

section Component_62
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
end Component_62

section Component_63
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial

lemma kroneckerPolynomial_monomial {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (e : Fin n →₀ ℕ) (a : R) :
    kroneckerPolynomial B (MvPolynomial.monomial e a)=
      Polynomial.monomial (kroneckerExponent B e) a := by
  classical
  unfold kroneckerPolynomial
  rw [MvPolynomial.eval₂Hom_monomial]
  have hp : e.prod (fun (i : Fin n) (k : ℕ)=>((Polynomial.X : Polynomial R)^(B^i.val))^k)=
      (Polynomial.X : Polynomial R)^(kroneckerExponent B e) := by
    rw [Finsupp.prod_fintype]
    · simp only [←pow_mul,Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold kroneckerExponent
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.mul_comm]
    · intro i
      simp
  rw [hp,Polynomial.C_mul_X_pow_eq_monomial]

lemma kroneckerPolynomial_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i < B) (he : ∀ i,e i < B) :
    (kroneckerPolynomial B p).coeff (kroneckerExponent B e)=p.coeff e := by
  classical
  have hExpand : kroneckerPolynomial B p=∑ f ∈ p.support,
      Polynomial.monomial (kroneckerExponent B f) (p.coeff f) := by
    unfold kroneckerPolynomial
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact kroneckerPolynomial_monomial B f (p.coeff f)
  rw [hExpand,Polynomial.finsetSum_coeff]
  calc
    _ = (Polynomial.monomial (kroneckerExponent B e) (p.coeff e)).coeff (kroneckerExponent B e) := by
      apply Finset.sum_eq_single e
      · intro f hf hfe
        rw [Polynomial.coeff_monomial]
        have hneq : kroneckerExponent B f≠kroneckerExponent B e := by
          intro hh
          apply hfe
          apply Finsupp.ext
          exact congrFun (kroneckerExponent_injective B hB f e (hSupport f hf) he hh)
        simp only [hneq,ite_false]
      · intro hnot
        simp only [Polynomial.coeff_monomial,ite_true]
        exact not_not.mp (fun hz => hnot (MvPolynomial.mem_support_iff.mpr hz))
    _ = p.coeff e := by simp
end APSCounting893.Main

end Component_63

section Component_64
set_option autoImplicit false
namespace APSCounting893.Main
lemma kroneckerPolynomial_coeff_natAbs_le_mass {n : ℕ} (B : ℕ)
    (p : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    ((kroneckerPolynomial B p).coeff q).natAbs ≤ integerPolynomialMass p := by
  classical
  have he : kroneckerPolynomial B p=∑ e ∈ p.support,
      Polynomial.monomial (kroneckerExponent B e) (p.coeff e) := by
    unfold kroneckerPolynomial
    conv_lhs=>rw [p.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun e he=>kroneckerPolynomial_monomial B e (p.coeff e))
  rw [he,Polynomial.finsetSum_coeff]
  apply (Int.natAbs_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp [integerPolynomialMass]
end APSCounting893.Main
end Component_64

section Component_65
set_option autoImplicit false
namespace APSCounting893.Main

lemma kroneckerPolynomial_degree_lt {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R)
    (hSupport : ∀ f ∈ p.support,∀ i,f i < B) :
    (kroneckerPolynomial B p).degree < (B^n : ℕ) := by
  classical
  unfold kroneckerPolynomial
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (B^n))).mpr
  intro f hf
  change (kroneckerPolynomial B (MvPolynomial.monomial f (p.coeff f))).degree < _
  rw [kroneckerPolynomial_monomial]
  exact (Polynomial.degree_monomial_le (kroneckerExponent B f) (p.coeff f)).trans_lt (by
    exact WithBot.coe_lt_coe.mpr (kroneckerExponent_lt B hB f (hSupport f hf)))
end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma kroneckerPolynomial_shifted_coeff_bounds {n : ℕ} (B l s : ℕ)
    (p : MvPolynomial (Fin n) ℤ)
    (hMass : integerPolynomialMass p ≤ (2*2^l)^(2^s)) :
    ∀ q : ℕ,-(2^((l+1)*2^s+1) : ℤ) ≤ (kroneckerPolynomial B p).coeff q ∧
      (kroneckerPolynomial B p).coeff q+(2^((l+1)*2^s+1) : ℤ) < (2^((l+1)*2^s+2) : ℤ) := by
  intro q
  have hAbs : ((kroneckerPolynomial B p).coeff q).natAbs ≤ 2^((l+1)*2^s) := by
    apply (kroneckerPolynomial_coeff_natAbs_le_mass B p q).trans
    simpa only [←pow_succ',←pow_mul] using hMass
  have hInt : |(kroneckerPolynomial B p).coeff q| ≤ (2^((l+1)*2^s) : ℤ) := by
    have hh := Int.ofNat_le.mpr hAbs
    simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using hh
  have hPow : (0 : ℤ) < 2^((l+1)*2^s) := by positivity
  constructor
  · have hh:=neg_abs_le ((kroneckerPolynomial B p).coeff q)
    rw [pow_succ]
    omega
  · have hh:=le_abs_self ((kroneckerPolynomial B p).coeff q)
    rw [show (l+1)*2^s+2=((l+1)*2^s+1)+1 by omega,pow_succ,pow_succ]
    omega
end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
namespace APSCounting893.Main

lemma bounded_natural_digits_block (B : ℕ) (hB : 0 < B) (a : List ℕ)
    (ha : ∀ x ∈ a,x < B) (q : ℕ) :
    Nat.ofDigits B a/B^q%B=a.getD q 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop q hB a ha,Nat.ofDigits_mod_eq_head!]
  have hHead : (a.drop q).head! = a.getD q 0 := by
    simp only [List.head!_eq_head?_getD,List.head?_drop,List.getD]
    rfl
  rw [hHead]
  apply Nat.mod_eq_of_lt
  by_cases hq : q < a.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact ha _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hB
end APSCounting893.Main
end Component_67

section Component_68
set_option autoImplicit false
namespace APSCounting893.Main

lemma ofDigits_range_map (B N : ℕ) (a : ℕ → ℕ) :
    Nat.ofDigits B ((List.range N).map a)=∑ i ∈ Finset.range N,a i*B^i := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,ih]
    simp only [List.map_singleton,Nat.ofDigits_singleton,List.length_map,List.length_range,Finset.sum_range_succ]
    rw [Nat.mul_comm (B^N)]
lemma naturalPolynomial_eval_ofDigits (p : Polynomial ℕ) (B N : ℕ) (hN : p.natDegree < N) :
    p.eval B=Nat.ofDigits B ((List.range N).map p.coeff) := by
  rw [Polynomial.eval_eq_sum_range' hN,ofDigits_range_map]
lemma naturalPolynomial_coeff_block (p : Polynomial ℕ) (B : ℕ) (hB : 0 < B)
    (hCoeff : ∀ i,p.coeff i < B) (q : ℕ) :
    p.eval B/B^q%B=p.coeff q := by
  rw [naturalPolynomial_eval_ofDigits p B (p.natDegree+1) (by omega),
    bounded_natural_digits_block B hB _ (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hCoeff i)]
  by_cases hq : q < p.natDegree+1
  · rw [List.getD_eq_getElem _ _ (by simpa using hq)]
    simp only [List.getElem_map,List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using (by omega : p.natDegree+1 ≤ q))]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
namespace APSCounting893.Main

def shiftedCoefficientDigits (p : Polynomial ℤ) (H N : ℕ) : List ℕ :=
  (List.range N).map (fun i=>(p.coeff i+(H : ℤ)).toNat)

lemma shiftedPolynomialValue_eq_digits (p : Polynomial ℤ) (B H N : ℕ)
    (hN : p.natDegree < N) (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i) :
    shiftedPolynomialValue p B H N=((Nat.ofDigits B (shiftedCoefficientDigits p H N) : ℕ) : ℤ) := by
  unfold shiftedPolynomialValue shiftedCoefficientDigits
  rw [ofDigits_range_map,Polynomial.eval_eq_sum_range' hN,Finset.mul_sum,←Finset.sum_add_distrib,
    Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by have hh:=hLower i (Finset.mem_range.mp hi);omega)]
  ring
lemma shiftedCoefficientDigits_lt (p : Polynomial ℤ) (B H N : ℕ)
    (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ) < (B : ℤ)) :
    ∀ x ∈ shiftedCoefficientDigits p H N,x < B := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hLow:=hLower i (List.mem_range.mp hi)
  have hUp:=hUpper i (List.mem_range.mp hi)
  exact (Int.toNat_lt (by omega : 0 ≤ p.coeff i+(H : ℤ))).mpr hUp
lemma signedPolynomial_coeff_block (p : Polynomial ℤ) (B H N : ℕ) (hB : 0 < B)
    (hN : p.natDegree < N)
    (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ) < (B : ℤ)) (q : ℕ) (hq : q < N) :
    (((shiftedPolynomialValue p B H N).toNat/B^q%B : ℕ) : ℤ)-(H : ℤ)=p.coeff q := by
  rw [shiftedPolynomialValue_eq_digits p B H N hN hLower,Int.toNat_natCast,
    bounded_natural_digits_block B hB _ (shiftedCoefficientDigits_lt p B H N hLower hUpper)]
  unfold shiftedCoefficientDigits
  rw [List.getD_eq_getElem _ _ (by simpa using hq)]
  simp only [List.getElem_map,List.getElem_range]
  rw [Int.toNat_of_nonneg (by have hh:=hLower q hq;omega)]
  omega
end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
namespace APSCounting893.Main
lemma signedPolynomial_packed_bound (p : Polynomial ℤ) (B H N : ℕ) (hB : 1 < B)
    (hN : p.natDegree < N) (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ) < (B : ℤ)) :
    0 ≤ shiftedPolynomialValue p B H N ∧
      (shiftedPolynomialValue p B H N).toNat < B^N := by
  rw [shiftedPolynomialValue_eq_digits p B H N hN hLower]
  constructor
  · exact Nat.cast_nonneg _
  · rw [Int.toNat_natCast]
    have hh := Nat.ofDigits_lt_base_pow_length hB
      (shiftedCoefficientDigits_lt p B H N hLower hUpper)
    simpa only [shiftedCoefficientDigits,List.length_map,List.length_range] using hh
end APSCounting893.Main
end Component_70

section Component_71
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decodedPackedPolynomial_degree_bound (x : Word) :
    (decodedPackedPolynomial x).natDegree < kroneckerPackingCount x := by
  let gs:=decodedPolynomialGates x
  let p:=rawPolynomialCircuitOutput x.length gs (decodedPolynomialWire x)
  have hDeg:=rawPolynomialCircuitOutput_degree_bound x.length gs (decodedPolynomialWire x)
  have hNum : p.1.totalDegree ≤ 2^gs.length := (le_max_left _ _).trans hDeg
  have hSupport : ∀ e ∈ p.1.support,∀ i,e i < kroneckerPackingRadix x := by
    intro e he i
    have hh:=(MvPolynomial.le_degreeOf_of_mem_support i he).trans
      ((MvPolynomial.degreeOf_le_totalDegree p.1 i).trans hNum)
    exact Nat.lt_succ_of_le hh
  have hh:=kroneckerPolynomial_degree_lt (kroneckerPackingRadix x)
    (by unfold kroneckerPackingRadix;positivity) p.1 hSupport
  by_cases hz : decodedPackedPolynomial x=0
  · rw [hz,Polynomial.natDegree_zero]
    unfold kroneckerPackingCount kroneckerPackingRadix
    positivity
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hh
lemma decodedPackedPolynomial_coeff_bounds (x : Word) :
    ∀ q : ℕ,-(2^(kroneckerPackingWidth x-1) : ℤ) ≤ (decodedPackedPolynomial x).coeff q ∧
      (decodedPackedPolynomial x).coeff q+(2^(kroneckerPackingWidth x-1) : ℤ)<
        (2^kroneckerPackingWidth x : ℤ) := by
  let gs:=decodedPolynomialGates x
  let l:=rawCoefficientEncodingSize gs
  let p:=rawPolynomialCircuitOutput x.length gs (decodedPolynomialWire x)
  have hM:=rawPolynomialCircuitOutput_mass_bound x.length gs (decodedPolynomialWire x)
    (2^l) (Nat.one_le_pow _ _ (by decide)) (rawCoefficientScalar_bound gs)
  have hNum : integerPolynomialMass p.1 ≤ (2*2^l)^(2^gs.length) := (le_max_left _ _).trans hM
  have hh:=kroneckerPolynomial_shifted_coeff_bounds (kroneckerPackingRadix x) l gs.length p.1 hNum
  have hw : kroneckerPackingWidth x-1=(l+1)*2^gs.length+1 := by
    dsimp [kroneckerPackingWidth,l,gs]
  rw [hw]
  exact hh
lemma decodedPackedInteger_bound (x : Word) :
    decodedPackedInteger x < 2^(kroneckerPackingWidth x*kroneckerPackingCount x) := by
  have hb:=decodedPackedPolynomial_coeff_bounds x
  have hh:=signedPolynomial_packed_bound (decodedPackedPolynomial x) (2^kroneckerPackingWidth x)
    (2^(kroneckerPackingWidth x-1)) (kroneckerPackingCount x)
    (by apply Nat.one_lt_two_pow;unfold kroneckerPackingWidth;omega)
    (decodedPackedPolynomial_degree_bound x) (fun i _=>(hb i).1) (fun i _=>(hb i).2)
  simpa only [decodedPackedInteger,←pow_mul] using hh.2
end APSCounting893.Main
end Component_71

section Component_72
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
end Component_72

section Component_73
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
end Component_73

section Component_74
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
end Component_74

section Component_75
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def decodedDenominatorResidue (q : Word × ℕ) : ℕ :=
  (residueCircuitOutput (max 2 q.2,(([] : RawAssignment),0))
    ((decodedPolynomialGates q.1).map sanitizedRawGate) (decodedPolynomialWire q.1)).2.1%max 2 q.2
lemma native_decodedDenominatorResidue : ComputableTidilyInPolyTime decodedDenominatorResidue
    (encPair encBits encNat) encNat := by
  have hi:=id' (encIn:=encPair encBits encNat)
  have hm:=native_power_modulus.comp hi.snd'
  have ha : ComputableTidilyInPolyTime (fun _ : Word × ℕ=>([] : RawAssignment))
      (encPair encBits encNat) encRawAssignment := const []
  have hz : ComputableTidilyInPolyTime (fun _ : Word × ℕ=>(0 : ℕ))
      (encPair encBits encNat) encNat := const 0
  have hPar:=hm.prod (ha.prod hz)
  have hGates:=(map native_sanitizedRawGate).comp (native_decodedPolynomialGates.comp hi.fst')
  have hWire:=native_decodedPolynomialWire.comp hi.fst'
  have hOut:=(native_residueCircuitOutput.comp ((hPar.prod hGates).prod hWire)).snd'.fst'
  exact (binary_mod' hOut hm).of_enc_eq (fun _=>rfl)
lemma decodedDenominatorResidue_cast (x : Word) (p : ℕ) :
    (decodedDenominatorResidue (x,p) : ZMod (max 2 p))=
      (decodedIntegerDenominator x : ZMod (max 2 p)) := by
  have hh:=residueCircuitOutput_raw_integer_cast x.length (max 2 p) (le_max_left _ _) []
    (fun _ : Fin x.length=>(0 : ZMod (max 2 p))) 0
    (fun i=>by simp [rawPointResidue,rawPointEntry,modSigned])
    (decodedPolynomialGates x) (decodedPolynomialWire x)
  have he:=congrArg Prod.snd hh
  change _=MvPolynomial.eval₂ (Int.castRingHom (ZMod (max 2 p))) _
    (rawPolynomialCircuitOutput x.length (decodedPolynomialGates x) (decodedPolynomialWire x)).2 at he
  rw [rawOutputDenominator_spec] at he
  simpa only [decodedDenominatorResidue,decodedIntegerDenominator,ZMod.natCast_mod,
    MvPolynomial.eval₂_C,Int.cast_natCast,residuePrimaryCast,Int.coe_castRingHom] using he
lemma decodedDenominatorResidue_correct (x : Word) (p : ℕ) :
    decodedDenominatorResidue (x,p)=decodedIntegerDenominator x%max 2 p := by
  have hh:decodedDenominatorResidue (x,p)%max 2 p=decodedIntegerDenominator x%max 2 p :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (decodedDenominatorResidue_cast x p)
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  have hb : decodedDenominatorResidue (x,p) < max 2 p := by
    unfold decodedDenominatorResidue
    exact Nat.mod_lt _ hp
  rwa [Nat.mod_eq_of_lt hb] at hh
end APSCounting893.Main
end Component_75

section Component_76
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
end Component_76

section Component_77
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
end Component_77

section Component_78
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
end Component_78

section Component_79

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
end Component_79

section Component_80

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
end Component_80

section Component_81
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
end Component_81

section Component_82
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
end Component_82

section Component_83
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
end Component_83

section Component_84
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
end Component_84

section Component_85
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def nativeResidueFamily (res : Word × ℕ → ℕ) (w : Word) : ℕ :=
  res (Turing.MultiTapeTM.unframe w,ofBits (Turing.MultiTapeTM.dropFrame w))
lemma native_nativeResidueFamily (res : Word × ℕ → ℕ)
    (hr : ComputableTidilyInPolyTime res (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (nativeResidueFamily res) encBits encNat :=
  hr.comp (ComputableTidilyInPolyTime.unframe.prod
    (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
def nativeResidueGraphTest (res : Word × ℕ → ℕ) (w : Word) : Bool :=
  decide (nativeResidueFamily res (Turing.MultiTapeTM.unframe w)=ofBits (Turing.MultiTapeTM.dropFrame w))
lemma nativeResidueGraph_level_zero (res : Word × ℕ → ℕ)
    (hr : ComputableTidilyInPolyTime res (encPair encBits encNat) encNat) :
    AtCHLevel 0 (NaturalGraphLanguage (nativeResidueFamily res)) := by
  have hNative : ComputableTidilyInPolyTime (nativeResidueGraphTest res) encBits encBool := by
    have hv:=(native_nativeResidueFamily res hr).comp ComputableTidilyInPolyTime.unframe
    have ht:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
    exact (decide_eq' hv ht).of_enc_eq (fun _=>rfl)
  have hh:=native_polynomial_simulation.2 (nativeResidueGraphTest res)
    hNative.computableInPolyTime (fun _=>False)
  have he : (fun w=>nativeResidueGraphTest res w=true)=NaturalGraphLanguage (nativeResidueFamily res) := by
    funext w
    apply propext
    simp only [nativeResidueGraphTest,NaturalGraphLanguage,decide_eq_true_eq]
  rw [he] at hh
  exact hh
lemma native_residue_binary_reconstruction (X width : Word → ℕ) (res : Word × ℕ → ℕ)
    (hr : ComputableTidilyInPolyTime res (encPair encBits encNat) encNat)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hCorrect : ∀ x p,p.Prime → p ≠ 2 → res (x,p)=X x%p)
    (hBound : ∀ x,X x < 2^width x) :
    AtCHLevel 984 (NaturalBitLanguage X) := by
  let H:=nativeResidueFamily res
  have hH:=native_nativeResidueFamily res hr
  obtain ⟨c,d,hsize⟩:=hH.polyBounded_length.exists_le
  have hSize : ∀ x,(H x).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hsize
  let delta:=fun q : Word × ℕ=>frame q.1++q.2.bits
  have hDelta : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits := by
    have hi:=id' (encIn:=encPair encBits encNat)
    exact bitsAppend ((bitsFrame encBits).comp hi.fst') (natBits.comp hi.snd')
  apply uniform_crt_to_binary_from_short_residues H X width 0 c d
    (nativeResidueGraph_level_zero res hr) hSize hw delta hDelta ?_ hBound
  intro x p hp hp2
  dsimp [H,nativeResidueFamily,delta]
  rw [unframe_frame_append,dropFrame_frame_append]
  simpa only [ofBits,Nat.foldr_bit_bits] using hCorrect x p hp hp2
end APSCounting893.Main
end Component_85

section Component_86
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma decodedIntegerDenominator_bound (x : Word) :
    decodedIntegerDenominator x < 2^(kroneckerPackingWidth x-1) := by
  let gs:=decodedPolynomialGates x
  let l:=rawCoefficientEncodingSize gs
  let out:=rawPolynomialCircuitOutput x.length gs (decodedPolynomialWire x)
  have hc:=integerPolynomial_coeff_le_mass out.2 0
  have hs:=rawOutputDenominator_spec x.length gs (decodedPolynomialWire x)
  change out.2=MvPolynomial.C (decodedIntegerDenominator x : ℤ) at hs
  rw [hs] at hc
  simp only [MvPolynomial.coeff_C,ite_true,Int.natAbs_natCast] at hc
  rw [←hs] at hc
  have hm:=rawPolynomialCircuitOutput_mass_bound x.length gs (decodedPolynomialWire x) (2^l)
    (Nat.one_le_pow _ _ (by decide)) (rawCoefficientScalar_bound gs)
  have hb : decodedIntegerDenominator x ≤ 2^((l+1)*2^gs.length) := by
    apply hc.trans
    have hh:integerPolynomialMass out.2 ≤ (2*2^l)^(2^gs.length) := (le_max_right _ _).trans hm
    simpa only [←pow_succ',←pow_mul] using hh
  have hw:kroneckerPackingWidth x-1=(l+1)*2^gs.length+1 := by rfl
  rw [hw]
  exact hb.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
lemma decodedIntegerDenominator_in_CH : AtCHLevel 984 (NaturalBitLanguage decodedIntegerDenominator) := by
  apply native_residue_binary_reconstruction decodedIntegerDenominator
    (fun x=>kroneckerPackingWidth x-1) decodedDenominatorResidue
    native_decodedDenominatorResidue
    (binary_sub' native_kroneckerPackingWidth (const 1)) ?_ decodedIntegerDenominator_bound
  intro x p hp hp2
  rw [decodedDenominatorResidue_correct,max_eq_right hp.two_le]
end APSCounting893.Main
end Component_86

section Component_87
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def decodedPackedResidue (q : Word × ℕ) : ℕ :=
  kroneckerPackedResidue
    (((q.1,(q.1.length,(kroneckerPackingRadix q.1,(kroneckerPackingWidth q.1,q.2)))),
      (decodedPolynomialGates q.1,decodedPolynomialWire q.1)),kroneckerPackingCount q.1)
lemma native_decodedPackedResidue : ComputableTidilyInPolyTime decodedPackedResidue
    (encPair encBits encNat) encNat := by
  have hi:=id' (encIn:=encPair encBits encNat)
  have hK:=native_kroneckerPackingRadix.comp hi.fst'
  have hW:=native_kroneckerPackingWidth.comp hi.fst'
  have hN:=native_kroneckerPackingCount.comp hi.fst'
  have hLen:=unary_to_binary.comp (length_bits.comp hi.fst')
  have hContext:=hi.fst'.prod (hLen.prod (hK.prod (hW.prod hi.snd')))
  have hGates:=native_decodedPolynomialGates.comp hi.fst'
  have hWire:=native_decodedPolynomialWire.comp hi.fst'
  exact (native_kroneckerPackedResidue.comp ((hContext.prod (hGates.prod hWire)).prod hN)).of_enc_eq (fun _=>rfl)
end APSCounting893.Main
end Component_87

section Component_88
set_option autoImplicit false
namespace APSCounting893.Main

lemma rawPointEntry_indexed_range (v : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    rawPointEntry ((List.range n).map (fun j=>(j,(false,v j)))) i=(false,v i) := by
  have hFind : ((List.range n).map (fun j=>(j,(false,v j)))).find?
      (fun e=>decide (e.1=i))=some (i,(false,v i)) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp,i,by simpa using hi,by simp,?_⟩
    intro j hj
    simp only [List.getElem_map,List.getElem_range]
    simp [show j≠i by omega]
  simp only [rawPointEntry,hFind,Option.getD_some]
end APSCounting893.Main
end Component_88

section Component_89
set_option autoImplicit false
namespace APSCounting893.Main

lemma kroneckerResidueAssignment_point (x : Word) (n B W p i : ℕ)
    (hn : n ≤ x.length) (hi : i < n) :
    rawPointResidue (max 2 p) (kroneckerResidueAssignment (x,(n,(B,(W,p))))) i=
      2^(W*B^i)%max 2 p := by
  unfold rawPointResidue kroneckerResidueAssignment
  rw [min_eq_left hn,rawPointEntry_indexed_range _ n i hi]
  simp only [modSigned,Bool.false_eq_true,ite_false]
  rw [kroneckerPowerResidue_correct x B W i p (by omega),Nat.mod_mod]
lemma kroneckerResidueAssignment_cast (x : Word) (n B W p : ℕ)
    (hn : n ≤ x.length) (i : Fin n) :
    (rawPointResidue (max 2 p) (kroneckerResidueAssignment (x,(n,(B,(W,p))))) i.val : ZMod (max 2 p))=
      (2 : ZMod (max 2 p))^(W*B^i.val) := by
  rw [kroneckerResidueAssignment_point x n B W p i.val hn i.isLt]
  simp only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat]
end APSCounting893.Main
end Component_89

section Component_90
set_option autoImplicit false
namespace APSCounting893.Main
lemma rawPointEntry_indexed_range_outside (v : ℕ → ℕ) (n i : ℕ) (hi : n ≤ i) :
    rawPointEntry ((List.range n).map (fun j=>(j,(false,v j)))) i=(false,0) := by
  have hFind : ((List.range n).map (fun j=>(j,(false,v j)))).find?
      (fun e=>decide (e.1=i))=none := by
    apply List.find?_eq_none.mpr
    intro e he
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
    simp only [List.mem_range] at hj
    simp [show j≠i by omega]
  simp only [rawPointEntry,hFind,Option.getD_none]
lemma kroneckerResidueAssignment_total_cast (x : Word) (B W p i : ℕ) :
    (rawPointResidue (max 2 p) (kroneckerResidueAssignment (x,(x.length,(B,(W,p))))) i :
      ZMod (max 2 p))=
      if h : i < x.length then (2 : ZMod (max 2 p))^(W*B^i) else 0 := by
  by_cases hi : i < x.length
  · rw [dif_pos hi]
    exact kroneckerResidueAssignment_cast x x.length B W p le_rfl ⟨i,hi⟩
  · rw [dif_neg hi]
    unfold rawPointResidue kroneckerResidueAssignment
    rw [min_self,rawPointEntry_indexed_range_outside _ _ _ (Nat.le_of_not_gt hi)]
    simp [modSigned]
end APSCounting893.Main
end Component_90

section Component_91
set_option autoImplicit false
namespace APSCounting893.Main
lemma kroneckerPolynomial_eval {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) (z : R) :
    (kroneckerPolynomial B p).eval z=MvPolynomial.eval (fun i=>z^(B^i.val)) p := by
  unfold kroneckerPolynomial
  change (Polynomial.evalRingHom z) ((MvPolynomial.eval₂Hom Polynomial.C
    (fun i=>Polynomial.X^(B^i.val))) p)=_
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom z).comp Polynomial.C=RingHom.id R := by
    ext a
    simp [Polynomial.coe_evalRingHom]
  rw [hC]
  simp only [map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  rfl
end APSCounting893.Main
end Component_91

section Component_92
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rawKroneckerResidue_numerator (x : Word) (B W p : ℕ) (gates : List RawGate) (wire : ℕ) :
    (((residueCircuitOutput (max 2 p,
      (kroneckerResidueAssignment (x,(x.length,(B,(W,p))))),0))
      (gates.map sanitizedRawGate) wire).1.1 : ZMod (max 2 p))=
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (max 2 p)))
        (fun i : Fin x.length=>(2 : ZMod (max 2 p))^(W*B^i.val))
        (rawPolynomialCircuitOutput x.length gates wire).1 := by
  have hh:=residueCircuitOutput_raw_integer_cast x.length (max 2 p) (le_max_left _ _)
    (kroneckerResidueAssignment (x,(x.length,(B,(W,p)))))
    (fun i : Fin x.length=>(2 : ZMod (max 2 p))^(W*B^i.val)) 0
    (fun i=>kroneckerResidueAssignment_total_cast x B W p i) gates wire
  exact congrArg Prod.fst hh
end APSCounting893.Main
end Component_92

section Component_93
set_option autoImplicit false
namespace APSCounting893.Main
lemma kroneckerPolynomial_eval_int_cast {n : ℕ} {R : Type} [CommRing R]
    (B : ℕ) (p : MvPolynomial (Fin n) ℤ) (z : ℤ) :
    (((kroneckerPolynomial B p).eval z : ℤ) : R)=
      MvPolynomial.eval₂ (Int.castRingHom R) (fun i=>(z : R)^(B^i.val)) p := by
  rw [kroneckerPolynomial_eval]
  change (Int.castRingHom R) ((MvPolynomial.eval₂Hom (RingHom.id ℤ)
    (fun i=>z^(B^i.val))) p)=_
  rw [MvPolynomial.map_eval₂Hom]
  simp only [RingHom.comp_id,map_pow]
  rfl
end APSCounting893.Main
end Component_93

section Component_94
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decodedPackedInteger_nonneg (x : Word) :
    0 ≤ shiftedPolynomialValue (decodedPackedPolynomial x) (2^kroneckerPackingWidth x)
      (2^(kroneckerPackingWidth x-1)) (kroneckerPackingCount x) := by
  rw [shiftedPolynomialValue_eq_digits _ _ _ _ (decodedPackedPolynomial_degree_bound x)
    (fun i _=>(decodedPackedPolynomial_coeff_bounds x i).1)]
  exact Nat.cast_nonneg _
lemma decodedPackedResidue_cast (x : Word) (p : ℕ) :
    (decodedPackedResidue (x,p) : ZMod (max 2 p))=(decodedPackedInteger x : ZMod (max 2 p)) := by
  let K:=kroneckerPackingRadix x
  let W:=kroneckerPackingWidth x
  let N:=kroneckerPackingCount x
  let gs:=decodedPolynomialGates x
  let wire:=decodedPolynomialWire x
  let P:=(rawPolynomialCircuitOutput x.length gs wire).1
  let A : KroneckerCircuitContext:=((x,(x.length,(K,(W,p)))),(gs,wire))
  change (offsetPackedResidue (p,(W,(N,(kroneckerCircuitResidue A).1.1))) : ZMod (max 2 p))=_
  rw [offsetPackedResidue_cast]
  dsimp only [kroneckerCircuitResidue,A]
  rw [rawKroneckerResidue_numerator]
  have hEval:=kroneckerPolynomial_eval_int_cast (R:=ZMod (max 2 p)) K P (2^W)
  have hPoint : (fun i : Fin x.length=>(((2^W : ℤ) : ZMod (max 2 p)))^(K^i.val))=
      (fun i : Fin x.length=>(2 : ZMod (max 2 p))^(W*K^i.val)) := by
    funext i
    simp only [Int.cast_pow,Int.cast_ofNat,←pow_mul]
  rw [hPoint] at hEval
  rw [←hEval]
  unfold decodedPackedInteger
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (decodedPackedInteger_nonneg x)]
  unfold shiftedPolynomialValue decodedPackedPolynomial
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    Nat.cast_pow,Nat.cast_ofNat,Int.cast_sum]
  all_goals rfl
lemma decodedPackedResidue_bound (x : Word) (p : ℕ) :
    decodedPackedResidue (x,p) < max 2 p := by
  unfold decodedPackedResidue kroneckerPackedResidue offsetPackedResidue modAdd
  exact Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))
lemma decodedPackedResidue_correct (x : Word) (p : ℕ) :
    decodedPackedResidue (x,p)=decodedPackedInteger x%max 2 p := by
  have hh:decodedPackedResidue (x,p)%max 2 p=decodedPackedInteger x%max 2 p :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (decodedPackedResidue_cast x p)
  rwa [Nat.mod_eq_of_lt (decodedPackedResidue_bound x p)] at hh
end APSCounting893.Main
end Component_94

section Component_95
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def coefficientSourceWidth (w : Word) : ℕ :=
  if w.headD false then
    if w.tail.headD false then kroneckerPackingWidth w.tail.tail
    else kroneckerPackingWidth w.tail.tail-1
  else kroneckerPackingWidth w.tail*kroneckerPackingCount w.tail

def coefficientSourceResidue (q : Word × ℕ) : ℕ :=
  if q.1.headD false then
    if q.1.tail.headD false then modularPower 2 (kroneckerPackingWidth q.1.tail.tail-1) q.2
    else decodedDenominatorResidue (q.1.tail.tail,q.2)
  else decodedPackedResidue (q.1.tail,q.2)
lemma native_coefficientSourceWidth : ComputableTidilyInPolyTime coefficientSourceWidth encBits encNat := by
  have ht:=bitsTail
  have htt:=bitsTail.comp ht
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  have hW:=native_kroneckerPackingWidth.comp htt
  have hDen:=binary_sub' hW (const 1)
  have hPack:=native_kroneckerPackingBound.comp ht
  exact (hHead.cond ((hHead.comp ht).cond hW hDen) hPack).of_enc_eq (fun _=>rfl)
lemma native_coefficientSourceResidue : ComputableTidilyInPolyTime coefficientSourceResidue
    (encPair encBits encNat) encNat := by
  have hi:=id' (encIn:=encPair encBits encNat)
  have ht:=bitsTail.comp hi.fst'
  have htt:=bitsTail.comp ht
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  have hTwo : ComputableTidilyInPolyTime (fun _ : Word × ℕ=>(2 : ℕ))
      (encPair encBits encNat) encNat := const 2
  have hW:=binary_sub' (native_kroneckerPackingWidth.comp htt) (const 1)
  have hOffset:=native_modularPower.comp (hi.snd'.prod (hTwo.prod hW))
  have hDen:=native_decodedDenominatorResidue.comp (htt.prod hi.snd')
  have hPack:=native_decodedPackedResidue.comp (ht.prod hi.snd')
  exact ((hHead.comp hi.fst').cond ((hHead.comp ht).cond hOffset hDen) hPack).of_enc_eq (fun _=>rfl)
lemma coefficientSourceResidue_correct (w : Word) (p : ℕ) (hp : p.Prime) :
    coefficientSourceResidue (w,p)=coefficientSourceValue w%p := by
  unfold coefficientSourceResidue coefficientSourceValue
  split_ifs
  · rw [modularPower_eq_pow_mod,max_eq_right hp.two_le]
  · rw [decodedDenominatorResidue_correct,max_eq_right hp.two_le]
  · rw [decodedPackedResidue_correct,max_eq_right hp.two_le]
lemma coefficientSourceValue_bound (w : Word) : coefficientSourceValue w < 2^coefficientSourceWidth w := by
  unfold coefficientSourceValue coefficientSourceWidth
  split_ifs
  · apply Nat.pow_lt_pow_right (by decide)
    apply Nat.sub_lt
    · unfold kroneckerPackingWidth;omega
    · decide
  · exact decodedIntegerDenominator_bound _
  · exact decodedPackedInteger_bound _
lemma coefficientSourceValue_in_CH : AtCHLevel 984 (NaturalBitLanguage coefficientSourceValue) :=
  native_residue_binary_reconstruction _ _ _ native_coefficientSourceResidue native_coefficientSourceWidth
    (fun w p hp _=>coefficientSourceResidue_correct w p hp) coefficientSourceValue_bound
end APSCounting893.Main
end Component_95

section Component_96
set_option autoImplicit false
namespace APSCounting893.Main
lemma decodedPackedInteger_coefficient_block (x : Word) (q : ℕ) (hq : q < kroneckerPackingCount x) :
    (((decodedPackedInteger x/2^(kroneckerPackingWidth x*q))%2^kroneckerPackingWidth x : ℕ) : ℤ)-
      (2^(kroneckerPackingWidth x-1) : ℤ)=(decodedPackedPolynomial x).coeff q := by
  have hb:=decodedPackedPolynomial_coeff_bounds x
  have hh:=signedPolynomial_coeff_block (decodedPackedPolynomial x) (2^kroneckerPackingWidth x)
    (2^(kroneckerPackingWidth x-1)) (kroneckerPackingCount x) (by positivity)
    (decodedPackedPolynomial_degree_bound x) (fun i _=>(hb i).1) (fun i _=>(hb i).2) q hq
  simpa only [decodedPackedInteger,←pow_mul,Nat.cast_pow,Nat.cast_ofNat] using hh
end APSCounting893.Main
end Component_96

section Component_97
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma coefficient_source_access_proof :
    AtCHLevel 984 (NaturalBitLanguage coefficientSourceValue) ∧
    ComputableTidilyInPolyTime kroneckerPackingRadix encBits encNat ∧
    ComputableTidilyInPolyTime kroneckerPackingWidth encBits encNat ∧
    ComputableTidilyInPolyTime kroneckerPackingCount encBits encNat ∧
    (∀ x,(decodedPackedPolynomial x).natDegree < kroneckerPackingCount x) ∧
    (∀ x,decodedIntegerDenominator x < 2^(kroneckerPackingWidth x-1)) ∧
    (∀ x q,q < kroneckerPackingCount x →
      (((decodedPackedInteger x/2^(kroneckerPackingWidth x*q))%2^kroneckerPackingWidth x : ℕ) : ℤ)-
        (2^(kroneckerPackingWidth x-1) : ℤ)=(decodedPackedPolynomial x).coeff q) := by
  exact ⟨coefficientSourceValue_in_CH,native_kroneckerPackingRadix,native_kroneckerPackingWidth,
    native_kroneckerPackingCount,decodedPackedPolynomial_degree_bound,decodedIntegerDenominator_bound,
    decodedPackedInteger_coefficient_block⟩
end APSCounting893.Main
end Component_97

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    AtCHLevel 984 (NaturalBitLanguage coefficientSourceValue) ∧
    ComputableTidilyInPolyTime kroneckerPackingRadix encBits encNat ∧
    ComputableTidilyInPolyTime kroneckerPackingWidth encBits encNat ∧
    ComputableTidilyInPolyTime kroneckerPackingCount encBits encNat ∧
    (∀ x,(decodedPackedPolynomial x).natDegree < kroneckerPackingCount x) ∧
    (∀ x,decodedIntegerDenominator x < 2^(kroneckerPackingWidth x-1)) ∧
    (∀ x q,q < kroneckerPackingCount x →
      (((decodedPackedInteger x/2^(kroneckerPackingWidth x*q))%2^kroneckerPackingWidth x : ℕ) : ℤ)-
        (2^(kroneckerPackingWidth x-1) : ℤ)=(decodedPackedPolynomial x).coeff q) := by
  exact coefficient_source_access_proof
