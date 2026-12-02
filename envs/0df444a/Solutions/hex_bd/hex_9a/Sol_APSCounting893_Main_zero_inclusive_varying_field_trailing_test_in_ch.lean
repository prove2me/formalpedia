-- Prove2me | solution 1 for APSCounting893.Main.zero_inclusive_varying_field_trailing_test_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:32:10.624336+00:00
-- url     : https://prove2.me/submissions/66dc546e-425b-48ad-9829-76f4bfcae0a0

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_e4.hex_c8.Thm_APSCounting893_Main_characteristic_free_trailing_test_in_ch
import Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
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
end Component_13

section Component_14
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
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientQueryPrefix (w : Word) : ℕ × Word:=(decodeNat w).getD (0,[])
def coefficientQueryHead (w : Word) : Word:=
  (coefficientQueryPrefix w).2.take (min (coefficientQueryPrefix w).1 w.length)
def coefficientQueryTail (w : Word) : Word:=
  (coefficientQueryPrefix w).2.drop (min (coefficientQueryPrefix w).1 w.length)
lemma native_coefficient_query_prefix :
    ComputableTidilyInPolyTime coefficientQueryPrefix encBits (encPair encNat encBits):=
  optionGetDWithInput native_decodeNat (const (0,[]))
lemma native_coefficient_query_head_tail :
    ComputableTidilyInPolyTime coefficientQueryHead encBits encBits ∧
    ComputableTidilyInPolyTime coefficientQueryTail encBits encBits := by
  have hP:=native_coefficient_query_prefix
  have hLen:=unary_to_binary.comp length_bits
  have hClampRaw:=ite_decide (binary_le' hP.fst' hLen) hP.fst' hLen
  have hClamp : ComputableTidilyInPolyTime
      (fun w : Word=>min (coefficientQueryPrefix w).1 w.length) encBits encNat:=by
    apply hClampRaw.of_enc_eq
    intro w
    by_cases h : (coefficientQueryPrefix w).1 ≤ w.length
    · simp only [Function.comp_apply,h,ite_true,min_eq_left h]
    · simp only [Function.comp_apply,h,ite_false,min_eq_right (by omega : w.length ≤ (coefficientQueryPrefix w).1)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun w=>Nat.min_le_right _ _)
  exact ⟨bitsTakeWithInput hP.snd' hUnary,bitsDropWithInput hP.snd' hUnary⟩
lemma coefficient_query_head_tail_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryHead (coefficientQuery x e p q)=x ∧
    coefficientQueryTail (coefficientQuery x e p q)=
      encodeList encodeNat (List.ofFn (fun i=>e i))++p.encode++encodeNat q := by
  have hPrefix : coefficientQueryPrefix (coefficientQuery x e p q)=
      (x.length,x++encodeList encodeNat (List.ofFn (fun i=>e i))++p.encode++encodeNat q):=by
    simp only [coefficientQueryPrefix,coefficientQuery,List.append_assoc,decodeNat_code,Option.getD_some]
  have hLength : x.length ≤ (coefficientQuery x e p q).length:=by
    simp only [coefficientQuery,List.length_append]
    omega
  simp only [coefficientQueryHead,coefficientQueryTail,hPrefix,min_eq_left hLength,List.append_assoc,
    List.take_left,List.drop_left,true_and]
def coefficientQueryExponentData (w : Word) : List ℕ × Word:=
  (decoderList decodeNat (coefficientQueryTail w)).getD ([],[])
lemma native_coefficient_query_exponent_data :
    ComputableTidilyInPolyTime coefficientQueryExponentData encBits (encPair (encList encNat) encBits):=
  optionGetDWithInput
    ((native_decoderList encNat decodeNat native_decodeNat).comp native_coefficient_query_head_tail.2)
    (const ([],[]))
lemma coefficient_query_exponent_data_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryExponentData (coefficientQuery x e p q)=
      (List.ofFn (fun i=>e i),p.encode++encodeNat q) := by
  have hParsed:=decoderList_mapped_code decodeNat encodeNat id (List.ofFn (fun i=>e i))
    (fun a _ rest=>decodeNat_code a rest) (fun a _=>by simp [encodeNat]) (p.encode++encodeNat q)
  unfold coefficientQueryExponentData
  rw [(coefficient_query_head_tail_code x e p q).2]
  simpa only [List.append_assoc,List.map_id,Option.getD_some] using congrArg
    (fun o : Option (List ℕ × Word)=>o.getD ([],[])) hParsed
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientQueryPartTag (w : Word) : ℕ:=
  let t:=(coefficientQueryExponentData w).2
  if t.headD false then 2 else if t.tail.headD false then 1 else 0
def coefficientQueryBitTail (w : Word) : Word:=
  let t:=(coefficientQueryExponentData w).2
  if t.headD false then t.tail else t.tail.tail
def coefficientQueryBitPosition (w : Word) : ℕ:=
  ((decodeNat (coefficientQueryBitTail w)).getD (0,[])).1
def coefficientQueryPartWord (tag : ℕ) : Word:=
  if tag=0 then [false,false] else if tag=1 then [false,true] else [true]
lemma native_coefficient_query_part_word :
    ComputableTidilyInPolyTime coefficientQueryPartWord encNat encBits:=
  ite_decide (decide_eq' (id' (encIn:=encNat)) (const 0)) (const [false,false])
    (ite_decide (decide_eq' (id' (encIn:=encNat)) (const 1)) (const [false,true]) (const [true]))
lemma native_coefficient_query_part_tag :
    ComputableTidilyInPolyTime coefficientQueryPartTag encBits encNat := by
  have ht:=native_coefficient_query_exponent_data.snd'
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (const 2) ((hHead.comp (bitsTail.comp ht)).cond (const 1) (const 0))
lemma native_coefficient_query_bit_tail :
    ComputableTidilyInPolyTime coefficientQueryBitTail encBits encBits := by
  have ht:=native_coefficient_query_exponent_data.snd'
  exact ((headD (encA:=encBool) (encL:=encBits) false).comp ht).cond
    (bitsTail.comp ht) (bitsTail.comp (bitsTail.comp ht))
lemma native_coefficient_query_bit_position :
    ComputableTidilyInPolyTime coefficientQueryBitPosition encBits encNat:=
  (optionGetDWithInput (native_decodeNat.comp native_coefficient_query_bit_tail) (const (0,[]))).fst'
lemma coefficient_query_parts_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryPartTag (coefficientQuery x e p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    coefficientQueryBitPosition (coefficientQuery x e p q)=q ∧
    coefficientQueryPartWord (coefficientQueryPartTag (coefficientQuery x e p q))=p.encode := by
  have hd : decodeNat (encodeNat q)=some (q,[]):=by simpa using decodeNat_code q []
  cases p <;> simp [coefficientQueryPartTag,coefficientQueryBitPosition,coefficientQueryBitTail,
    coefficient_query_exponent_data_code,CoefficientPart.encode,coefficientQueryPartWord,hd]
lemma coefficient_query_part_tag_le (w : Word) : coefficientQueryPartTag w ≤ 2:=by
  unfold coefficientQueryPartTag
  dsimp only
  split_ifs <;> omega

def coefficientQueryCanonicalCode (w : Word) : Word:=
  encodeNat (coefficientQueryHead w).length++coefficientQueryHead w++
    encodeList encodeNat (coefficientQueryExponentData w).1++
    coefficientQueryPartWord (coefficientQueryPartTag w)++encodeNat (coefficientQueryBitPosition w)
def coefficientQueryCanonicalValid (w : Word) : Bool:=
  decide ((coefficientQueryExponentData w).1.length=4) && decide (w=coefficientQueryCanonicalCode w)
lemma native_coefficient_query_canonical_code :
    ComputableTidilyInPolyTime coefficientQueryCanonicalCode encBits encBits := by
  have hh:=native_coefficient_query_head_tail.1
  have hHeadLength:=unary_to_binary.comp (length_bits.comp hh)
  have hFirst:=bitsAppend (native_encodeNat.comp hHeadLength) hh
  have hExponents:=(native_encodeList encNat encodeNat native_encodeNat).comp native_coefficient_query_exponent_data.fst'
  exact bitsAppend (bitsAppend (bitsAppend hFirst hExponents)
    (native_coefficient_query_part_word.comp native_coefficient_query_part_tag))
    (native_encodeNat.comp native_coefficient_query_bit_position)
lemma native_coefficient_query_canonical_valid :
    ComputableTidilyInPolyTime coefficientQueryCanonicalValid encBits encBool:=
  bool_and' (decide_eq' (unary_to_binary.comp ((length_list encNat).comp native_coefficient_query_exponent_data.fst'))
    (const 4)) (decide_eq' (id' (encIn:=encBits)) native_coefficient_query_canonical_code)
lemma coefficient_query_canonical_valid_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryCanonicalValid (coefficientQuery x e p q)=true := by
  obtain ⟨hTag,hPosition,hPart⟩:=coefficient_query_parts_code x e p q
  simp only [coefficientQueryCanonicalValid,coefficient_query_exponent_data_code,List.length_ofFn,
    decide_true,Bool.true_and,decide_eq_true_eq,coefficientQueryCanonicalCode,
    (coefficient_query_head_tail_code x e p q).1,hPart,hPosition]
  rfl
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma four_coordinate_list_reconstruct (ds : List ℕ) (hLength : ds.length=4) :
    List.ofFn (fun i : Fin 4=>ds.getD i.val 0)=ds := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,hLength]
  · intro i hi hj
    simpa only [List.getElem_ofFn] using List.getD_eq_getElem ds 0 hj
noncomputable def coefficientQueryParsedExponent (w : Word) : Fin 4 →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>(coefficientQueryExponentData w).1.getD i.val 0)
def coefficientQueryParsedPart (w : Word) : CoefficientPart:=
  if coefficientQueryPartTag w=0 then .sign else
    if coefficientQueryPartTag w=1 then .numerator else .denominator
lemma coefficient_query_parsed_part_word (w : Word) :
    coefficientQueryPartWord (coefficientQueryPartTag w)=(coefficientQueryParsedPart w).encode := by
  unfold coefficientQueryPartWord coefficientQueryParsedPart
  split_ifs <;> rfl
lemma coefficient_query_canonical_valid_iff (w : Word) :
    coefficientQueryCanonicalValid w=true ↔
      ∃ (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ),w=coefficientQuery x e p q := by
  constructor
  · intro hValid
    have hh : (coefficientQueryExponentData w).1.length=4 ∧ w=coefficientQueryCanonicalCode w:=by
      simpa only [coefficientQueryCanonicalValid,Bool.and_eq_true,decide_eq_true_eq] using hValid
    refine ⟨coefficientQueryHead w,coefficientQueryParsedExponent w,
      coefficientQueryParsedPart w,coefficientQueryBitPosition w,?_⟩
    conv_lhs => rw [hh.2]
    unfold coefficientQueryCanonicalCode coefficientQuery
    have hList : List.ofFn (fun i=>coefficientQueryParsedExponent w i)=(coefficientQueryExponentData w).1:=by
      exact four_coordinate_list_reconstruct _ hh.1
    rw [hList,coefficient_query_parsed_part_word]
  · rintro ⟨x,e,p,q,rfl⟩
    exact coefficient_query_canonical_valid_code x e p q
end APSCounting893.Main
end Component_18

section Component_19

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
end Component_19

section Component_20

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
end Component_20

section Component_21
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
end Component_21

section Component_22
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
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma InCountingHierarchy.native_preimage_general {A : Language} (hA : InCountingHierarchy A)
    (f : Word → Word) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    InCountingHierarchy (fun x => A (f x)) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x => [false,false]++f x)
    (bitsAppend (const [false,false]) hf).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,false]++f x)) = (fun x => A (f x)) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.complement_general {A : Language} (hA : InCountingHierarchy A) :
    InCountingHierarchy (fun x => ¬ A x) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x : Word => [false,true]++x)
    (bitsAppend (const [false,true]) (id' (encIn:=encBits))).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,true]++x)) = (fun x => ¬ A x) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.union_general {A B : Language}
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x => A x ∨ B x) := by
  have h := (counting_hierarchy_intersection _ _
    hA.complement_general hB.complement_general).complement_general
  have he : (fun x => ¬ (¬ A x ∧ ¬ B x)) = (fun x => A x ∨ B x) := by
    funext x
    apply propext
    tauto
  rw [he] at h
  exact h

lemma native_bool_language_in_ch (f : Word → Bool)
    (hf : ComputableTidilyInPolyTime f encBits encBool) :
    InCountingHierarchy (fun x => f x = true) := by
  have hFalse : AtCHLevel 0 (fun _ : Word => False) := by
    simpa only [Bool.false_eq_true] using constant_atCHLevel 0 false
  have h := hFalse.native_tagged_preimage (fun x => [true,f x])
    (bitsCons (const true) (bitsCons hf (const []))).computableInPolyTime
  have he : (fun x => taggedOracle (fun _ => False) [true,f x]) =
      (fun x => f x = true) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- Keep the input and exponents, and ask whether that coefficient is zero. -/
def supportCoefficientZeroQuery (w : Word) : Word :=
  encodeNat (coefficientQueryHead w).length++coefficientQueryHead w++
    encodeList encodeNat (coefficientQueryExponentData w).1++
    CoefficientPart.numerator.encode++encodeNat 0
lemma support_coefficient_zero_query_native :
    ComputableTidilyInPolyTime supportCoefficientZeroQuery encBits encBits := by
  have hh:=native_coefficient_query_head_tail.1
  have hHeadLength:=unary_to_binary.comp (length_bits.comp hh)
  have hFirst:=bitsAppend (native_encodeNat.comp hHeadLength) hh
  have hExponents:=(native_encodeList encNat encodeNat native_encodeNat).comp
    native_coefficient_query_exponent_data.fst'
  exact bitsAppend (bitsAppend (bitsAppend hFirst hExponents)
    (const CoefficientPart.numerator.encode)) (const (encodeNat 0))
lemma support_coefficient_zero_query_code (x : Word) (e : Fin 4 →₀ ℕ)
    (part : CoefficientPart) (q : ℕ) :
    supportCoefficientZeroQuery (coefficientQuery x e part q)=coefficientQuery x e .numerator 0 := by
  unfold supportCoefficientZeroQuery
  rw [(coefficient_query_head_tail_code x e part q).1,coefficient_query_exponent_data_code]
  rfl
def supportCoefficientPartCheck (tag : ℕ) (w : Word) : Bool :=
  coefficientQueryCanonicalValid w &&
    (decide (coefficientQueryBitPosition w=0) && decide (coefficientQueryPartTag w=tag))
lemma support_coefficient_part_check_native (tag : ℕ) :
    ComputableTidilyInPolyTime (supportCoefficientPartCheck tag) encBits encBool :=
  bool_and' native_coefficient_query_canonical_valid
    (bool_and' (decide_eq' native_coefficient_query_bit_position (const 0))
      (decide_eq' native_coefficient_query_part_tag (const tag)))
end APSCounting893.Main
end Component_24

section Component_25

set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) (k : ℕ) :
    coefficientIn v k (0 : MvPolynomial (Fin n) K) = 0 := by
  simp [coefficientIn]

lemma coefficientIn_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (e : Fin n →₀ ℕ) (a : K) :
    coefficientIn v k (monomial e a) =
      if e v = k then monomial (e - Finsupp.single v k) a else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficientIn_zero]
  · simp [coefficientIn, support_monomial, ha]

lemma coefficientIn_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p + q) = coefficientIn v k p + coefficientIn v k q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) =
    Finsupp.sum (AddMonoidAlgebra.coeff p)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) +
    Finsupp.sum (AddMonoidAlgebra.coeff q)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0)
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; split_ifs <;> simp
  · intro e a b; split_ifs <;> simp

lemma coefficientIn_sum {K : Type} [CommRing K] {n : ℕ} {ι : Type}
    (v : Fin n) (k : ℕ) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    coefficientIn v k (∑ i ∈ s, p i) = ∑ i ∈ s, coefficientIn v k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientIn_zero]
  | @insert i s hi ih => simp [hi, coefficientIn_add, ih]

lemma coefficientIn_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (coefficientIn v k p).coeff e =
      if e v = 0 then p.coeff (e + Finsupp.single v k) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientIn_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial d a =>
    rw [coefficientIn_monomial]
    by_cases hd : d v = k
    · rw [if_pos hd]
      by_cases he : e v = 0
      · rw [if_pos he, coeff_monomial, coeff_monomial]
        have hle : Finsupp.single v k ≤ d := Finsupp.single_le_iff.mpr hd.ge
        have hi : d - Finsupp.single v k = e ↔ d = e + Finsupp.single v k := by
          constructor
          · intro h; rw [← h, tsub_add_cancel_of_le hle]
          · intro h; simp [h]
        simp only [hi]
      · rw [if_neg he, coeff_monomial]
        have hi : d - Finsupp.single v k ≠ e := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f v) h
          simp [Finsupp.tsub_apply, hd] at this
          exact he this.symm
        simp [hi]
    · rw [if_neg hd, coeff_zero]
      split_ifs with he
      · rw [coeff_monomial]
        have hi : d ≠ e + Finsupp.single v k := by
          intro h; apply hd
          simpa [he] using congrArg (fun f : Fin n →₀ ℕ => f v) h
        simp [hi]
      · rfl

lemma coefficientIn_ne_zero_iff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k p ≠ 0 ↔ ∃ e ∈ p.support, e v = k := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    rw [coefficientIn_coeff] at he
    split_ifs at he with hv
    · refine ⟨e + Finsupp.single v k, mem_support_iff.mpr he, ?_⟩
      simp [hv]
    · exact (he rfl).elim
  · rintro ⟨e, he, hv⟩ h
    have ha : (e - Finsupp.single v k) v = 0 := by simp [Finsupp.tsub_apply, hv]
    have hb : e - Finsupp.single v k + Finsupp.single v k = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.ge)
    have := congrArg (coeff (e - Finsupp.single v k)) h
    simpa [coefficientIn_coeff, ha, hb, mem_support_iff.mp he] using this

lemma trailingCoefficient_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    trailingCoefficient v p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  rw [trailingCoefficient, dif_pos hs, coefficientIn_ne_zero_iff]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))

lemma coefficientIn_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    (coefficientIn v k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coefficientIn_coeff] at hc
  split_ifs at hc with hv
  · have hd := le_totalDegree (mem_support_iff.mpr hc)
    have hadd : (e + Finsupp.single v k).sum (fun _ a => a) =
        e.sum (fun _ a => a) + k := by
      simp [Finsupp.sum_add_index']
    rw [hadd] at hd
    exact (Nat.le_add_right _ _).trans hd
  · exact (hc rfl).elim

lemma trailingCoefficient_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    (trailingCoefficient v p).totalDegree ≤ p.totalDegree := by
  classical
  unfold trailingCoefficient
  split_ifs
  · exact coefficientIn_totalDegree_le ..
  · simp

lemma trailingCoefficient_eq_of_min {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ)
    (hk : coefficientIn v k p ≠ 0)
    (hmin : ∀ j < k, coefficientIn v j p = 0) :
    trailingCoefficient v p = coefficientIn v k p := by
  classical
  obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v k p).mp hk
  have hs : p.support.Nonempty := ⟨e, he⟩
  rw [trailingCoefficient, dif_pos hs]
  congr 1
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨e, he, hv⟩
  · by_contra h
    have hlt := Nat.lt_of_not_ge h
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e v)))
    have hz := hmin _ hlt
    exact ((coefficientIn_ne_zero_iff v _ p).mpr ⟨d, hd, heq⟩) hz

lemma coefficientIn_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (MvPolynomial.map f p) =
      MvPolynomial.map f (coefficientIn v k p) := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_map]
  split_ifs <;> simp

lemma trailingCoefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.map f (trailingCoefficient v p) ≠ 0) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h] at hp
  let k := (p.support.image (fun e => e v)).min' (hs.image _)
  have htc : trailingCoefficient v p = coefficientIn v k p := by
    simp [trailingCoefficient, hs, k]
  rw [htc] at hp ⊢
  rw [← coefficientIn_map] at hp ⊢
  apply trailingCoefficient_eq_of_min v _ k hp
  intro j hj
  rw [coefficientIn_map]
  have hz : coefficientIn v j p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v j p).mp h
    have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz]

lemma specializeParameters_monomial {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (e : Fin (s + (k + 1)) →₀ ℕ) (a : ℚ) :
    specializeParameters theta (monomial e a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)))
        (algebraMap ℚ K a * ∏ i : Fin s, theta i ^ e (i.castAdd (k + 1))) := by
  classical
  simp only [specializeParameters, eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod_pow]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [monomial_eq]
  simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp [map_mul, map_prod, map_pow, mul_assoc]

lemma specializeParameters_coefficientIn {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1)) (j : ℕ)
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) :
    specializeParameters theta (coefficientIn (v.natAdd s) j p) =
      coefficientIn v j (specializeParameters theta p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coefficientIn_add, specializeParameters, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial e a =>
    rw [coefficientIn_monomial, specializeParameters_monomial, coefficientIn_monomial]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with he
    · rw [specializeParameters_monomial]
      have haux : Finsupp.equivFunOnFinite.symm
          (fun i : Fin (k + 1) => (e - Finsupp.single (v.natAdd s) j) (i.natAdd s)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)) -
            Finsupp.single v j := by
        ext i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      rw [haux]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      have hn : i.castAdd (k + 1) ≠ v.natAdd s := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hn, Ne.symm hn]
    · simp [specializeParameters]

lemma totalDegree_eval₂_linear {K L : Type} [CommRing K] [CommRing L] {n m : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial (Fin m) L)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  simpa [Finsupp.sum_fintype] using (le_totalDegree he)

lemma specializeParameters_trailingCoefficient {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ)
    (hp : specializeParameters theta (trailingCoefficient (v.natAdd s) p) ≠ 0) :
    specializeParameters theta (trailingCoefficient (v.natAdd s) p) =
      trailingCoefficient v (specializeParameters theta p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h, specializeParameters] at hp
  let j := (p.support.image (fun e => e (v.natAdd s))).min' (hs.image _)
  have htc : trailingCoefficient (v.natAdd s) p = coefficientIn (v.natAdd s) j p := by
    simp [trailingCoefficient, hs, j]
  rw [htc, specializeParameters_coefficientIn] at hp ⊢
  symm
  apply trailingCoefficient_eq_of_min v _ j hp
  intro i hi
  rw [← specializeParameters_coefficientIn]
  have hz : coefficientIn (v.natAdd s) i p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff (v.natAdd s) i p).mp h
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz, specializeParameters]

lemma specialization_nonzero_witness {s k : ℕ}
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : MvPolynomial (Fin s) ℚ,
      A ≠ 0 ∧ A.totalDegree ≤ p.totalDegree ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        eval₂ (algebraMap ℚ K) theta A ≠ 0 → specializeParameters theta p ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (s + (k + 1)) → ℚ, eval x p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa using h x
  let z : Fin (k + 1) → ℚ := fun i => x (i.natAdd s)
  let freeze : MvPolynomial (Fin (s + (k + 1))) ℚ →+* MvPolynomial (Fin s) ℚ :=
    eval₂Hom C (Fin.addCases X (fun i => C (z i)))
  have commute (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K) :
      (eval₂Hom (algebraMap ℚ K) theta).comp freeze =
        (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i))).comp
          (eval₂Hom (C.comp (algebraMap ℚ K)) (Fin.addCases (fun i => C (theta i)) X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [freeze]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [freeze]
      · intro j; simp [freeze]
  refine ⟨freeze p, ?_, ?_, ?_⟩
  · intro h
    have hcomp : (eval₂Hom (RingHom.id ℚ) (fun i => x (i.castAdd (k + 1)))).comp freeze =
        eval₂Hom (RingHom.id ℚ) x := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [freeze]
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [freeze]
        · intro j; simp [freeze, z]
    apply hx
    change (eval₂Hom (RingHom.id ℚ) x) p = 0
    rw [← hcomp, RingHom.comp_apply, h, map_zero]
  · apply totalDegree_eval₂_linear (RingHom.id ℚ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  · intro K _ _ theta hA hz
    apply hA
    change (eval₂Hom (algebraMap ℚ K) theta) (freeze p) = 0
    rw [← RingHom.comp_apply, commute K theta, RingHom.comp_apply]
    change (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i)))
      (specializeParameters theta p) = 0
    rw [hz, map_zero]

lemma nestedTrailing_specialization_aux {s k : ℕ}
    (order : List (Fin (k + 1)))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : Fin order.length → MvPolynomial (Fin s) ℚ,
      (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ p.totalDegree) ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        (∀ i, eval₂ (algebraMap ℚ K) theta (A i) ≠ 0) →
        specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) p) =
          nestedTrailing order (specializeParameters theta p) := by
  classical
  induction order generalizing p with
  | nil =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro K _ _ theta h
      rfl
  | cons v order ih =>
    let q := trailingCoefficient (v.natAdd s) p
    have hq : q ≠ 0 := trailingCoefficient_ne_zero _ _ hp
    obtain ⟨a, ha, had, haw⟩ := specialization_nonzero_witness q hq
    obtain ⟨B, hB, hBw⟩ := ih q hq
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro ha (had.trans (trailingCoefficient_totalDegree_le _ _))
      · simpa using And.intro (hB j).1
          ((hB j).2.trans (trailingCoefficient_totalDegree_le _ _))
    · intro K _ _ theta hA
      have hqa : specializeParameters theta q ≠ 0 := haw K theta (by simpa using hA 0)
      have htc := specializeParameters_trailingCoefficient theta v p hqa
      have htail : ∀ i, eval₂ (algebraMap ℚ K) theta (B i) ≠ 0 := by
        intro i; simpa using hA i.succ
      have hrec := hBw K theta htail
      change specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) q) =
        nestedTrailing order (trailingCoefficient v (specializeParameters theta p))
      rw [← htc]
      exact hrec

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma coefficientIn_zero_pattern {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (v : Fin n) (j : ℕ)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    ∀ e,(coefficientIn v j p).coeff e=0 ↔ (coefficientIn v j q).coeff e=0 := by
  intro e
  rw [coefficientIn_coeff,coefficientIn_coeff]
  split_ifs <;> simp only [hZero,iff_self]
lemma trailingCoefficient_zero_pattern {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (v : Fin n)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    ∀ e,(trailingCoefficient v p).coeff e=0 ↔ (trailingCoefficient v q).coeff e=0 := by
  classical
  have hSupport : p.support=q.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff,not_congr (hZero e)]
  intro e
  simp only [trailingCoefficient,hSupport]
  split_ifs with h
  · exact coefficientIn_zero_pattern v _ p q hZero e
  · simp
lemma trailing_zero_support_invariant {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (order : List (Fin n)) (horder : order.Nodup)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    MvPolynomial.eval (fun _ => (0 : K)) (nestedTrailing order p)=0 ↔
      MvPolynomial.eval (fun _ => (0 : L)) (nestedTrailing order q)=0 := by
  induction order generalizing p q with
  | nil => simpa only [nestedTrailing,List.foldl_nil,MvPolynomial.eval_zero',MvPolynomial.constantCoeff_eq] using hZero 0
  | cons v vs ih =>
      change MvPolynomial.eval (fun _ => (0 : K))
        (nestedTrailing vs (trailingCoefficient v p))=0 ↔ _
      exact ih (List.nodup_cons.mp horder).2 (trailingCoefficient v p)
        (trailingCoefficient v q) (trailingCoefficient_zero_pattern v p q hZero)
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def trailingMarkerExponent (D : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (D+1)+Finsupp.single 3 1
lemma trailing_marker_exponent_first (D : ℕ) : trailingMarkerExponent D 0=D+1 := by
  simp [trailingMarkerExponent]
lemma trailing_marker_outside {K : Type} [CommRing K] (p : MvPolynomial (Fin 4) K)
    (D : ℕ) (hD : p.totalDegree≤D) : p.coeff (trailingMarkerExponent D)=0 := by
  by_contra h
  have he := (MvPolynomial.le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff.mpr h)).trans
    ((MvPolynomial.degreeOf_le_totalDegree p 0).trans hD)
  rw [trailing_marker_exponent_first] at he
  omega
lemma trailing_marker_nonzero {K : Type} [CommRing K] [Nontrivial K]
    (p : MvPolynomial (Fin 4) K) (D : ℕ) (hD : p.totalDegree≤D) :
    p+MvPolynomial.monomial (trailingMarkerExponent D) 1≠0 := by
  intro hz
  have h := congrArg (MvPolynomial.coeff (trailingMarkerExponent D)) hz
  simp only [MvPolynomial.coeff_add,trailing_marker_outside p D hD,
    MvPolynomial.coeff_monomial,ite_true,zero_add,MvPolynomial.coeff_zero] at h
  exact one_ne_zero h
lemma trailing_monomial_one {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (v : Fin n) (e : Fin n →₀ ℕ) :
    trailingCoefficient v (MvPolynomial.monomial e (1:K)) =
      MvPolynomial.monomial (e-Finsupp.single v (e v)) 1 := by
  classical
  rw [trailingCoefficient_eq_of_min v _ (e v)]
  · simp only [coefficientIn_monomial,ite_true]
  · rw [coefficientIn_ne_zero_iff]
    exact ⟨e,by simp,rfl⟩
  · intro j hj
    rw [coefficientIn_monomial,if_neg (by omega)]
lemma trailing_marker_preserves_first {K : Type} [CommRing K] [Nontrivial K]
    (p : MvPolynomial (Fin 4) K) (hp : p≠0) (D : ℕ) (hD : p.totalDegree≤D) :
    trailingCoefficient 0 (p+MvPolynomial.monomial (trailingMarkerExponent D) 1)=
      trailingCoefficient 0 p := by
  classical
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let k := (p.support.image (fun e => e 0)).min' (hs.image _)
  obtain ⟨e,he,hek⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e 0)))
  have hK : k≤D := by
    change (p.support.image (fun e => e 0)).min' (hs.image _)≤D
    rw [←hek]
    exact (MvPolynomial.le_degreeOf_of_mem_support 0 he).trans
      ((MvPolynomial.degreeOf_le_totalDegree p 0).trans hD)
  have hCoeff (j : ℕ) (hj : j≤D) :
      coefficientIn 0 j (p+MvPolynomial.monomial (trailingMarkerExponent D) 1)=coefficientIn 0 j p := by
    rw [coefficientIn_add,coefficientIn_monomial,if_neg (by rw [trailing_marker_exponent_first];omega),add_zero]
  have hKNonzero : coefficientIn 0 k p≠0 :=
    (coefficientIn_ne_zero_iff 0 k p).mpr ⟨e,he,hek⟩
  have hMin (j : ℕ) (hj : j<k) : coefficientIn 0 j p=0 := by
    by_contra hz
    obtain ⟨a,ha,haj⟩ := (coefficientIn_ne_zero_iff 0 j p).mp hz
    have hLe : k≤j := by
      change (p.support.image (fun e => e 0)).min' (hs.image _)≤j
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,ha,haj⟩)
    omega
  rw [trailingCoefficient_eq_of_min 0 p k hKNonzero hMin]
  rw [←hCoeff k hK]
  apply trailingCoefficient_eq_of_min
  · rwa [hCoeff k hK]
  · intro j hj
    rw [hCoeff j (by omega),hMin j hj]
lemma trailing_marker_preserves_test {K : Type} [CommRing K] [Nontrivial K]
    (p : MvPolynomial (Fin 4) K) (D : ℕ) (hD : p.totalDegree≤D) :
    MvPolynomial.eval (fun _ => (0:K))
        (nestedTrailing [0,1,2] (p+MvPolynomial.monomial (trailingMarkerExponent D) 1))=0 ↔
      MvPolynomial.eval (fun _ => (0:K)) (nestedTrailing [0,1,2] p)=0 := by
  classical
  by_cases hp : p=0
  · subst p
    have he : trailingMarkerExponent D-Finsupp.single 0 (trailingMarkerExponent D 0)=
        Finsupp.single 3 1 := by
      ext i
      fin_cases i <;> simp [trailingMarkerExponent,Finsupp.tsub_apply]
    have he1 : (Finsupp.single (3:Fin 4) 1 : Fin 4 →₀ ℕ)-Finsupp.single 1
        ((Finsupp.single (3:Fin 4) 1 : Fin 4 →₀ ℕ) 1)=Finsupp.single 3 1 := by simp
    have he2 : (Finsupp.single (3:Fin 4) 1 : Fin 4 →₀ ℕ)-Finsupp.single 2
        ((Finsupp.single (3:Fin 4) 1 : Fin 4 →₀ ℕ) 2)=Finsupp.single 3 1 := by simp
    simp only [zero_add,nestedTrailing,List.foldl_cons,List.foldl_nil,
      trailing_monomial_one,he,he1,he2]
    have hNe : (Finsupp.single (3:Fin 4) 1 : Fin 4 →₀ ℕ)≠0 := by simp
    have hZero (v : Fin 4) : trailingCoefficient v (0 : MvPolynomial (Fin 4) K)=0 := by
      simp [trailingCoefficient]
    simp only [hZero,MvPolynomial.eval_zero',MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_monomial,if_neg hNe,MvPolynomial.coeff_zero]
  · simp only [nestedTrailing,List.foldl_cons,List.foldl_nil]
    rw [trailing_marker_preserves_first p hp D hD]
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def trailingMarkerQuery (D : Word → ℕ) (w : Word) : Bool :=
  decide ((coefficientQueryExponentData w).1.getD 0 0=D (coefficientQueryHead w)+1) &&
    (decide ((coefficientQueryExponentData w).1.getD 1 0=0) &&
      (decide ((coefficientQueryExponentData w).1.getD 2 0=0) &&
        decide ((coefficientQueryExponentData w).1.getD 3 0=1)))
lemma native_trailing_marker_query (D : Word → ℕ)
    (hD : ComputableTidilyInPolyTime D encBits encNat) :
    ComputableTidilyInPolyTime (trailingMarkerQuery D) encBits encBool := by
  have hExp : ComputableTidilyInPolyTime (fun w : Word => (coefficientQueryExponentData w).1) encBits (encList encNat) := native_coefficient_query_exponent_data.fst'
  have h0 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 0)
  have h1 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 1)
  have h2 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 2)
  have h3 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 3)
  exact bool_and' (decide_eq' h0 (binary_add' (hD.comp native_coefficient_query_head_tail.1) (const 1)))
    (bool_and' (decide_eq' h1 (const 0)) (bool_and' (decide_eq' h2 (const 0)) (decide_eq' h3 (const 1))))
lemma trailing_marker_query_code (D : Word → ℕ) (x : Word) (e : Fin 4 →₀ ℕ)
    (part : CoefficientPart) (q : ℕ) :
    trailingMarkerQuery D (coefficientQuery x e part q)=true ↔ e=trailingMarkerExponent (D x) := by
  classical
  simp only [trailingMarkerQuery,coefficient_query_exponent_data_code,
    (coefficient_query_head_tail_code x e part q).1,Bool.and_eq_true,decide_eq_true_eq]
  have hGet (i : ℕ) (hi : i<4) : (List.ofFn (fun j : Fin 4 => e j)).getD i 0=e ⟨i,hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
  rw [hGet 0 (by decide),hGet 1 (by decide),hGet 2 (by decide),hGet 3 (by decide)]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    change e (0:Fin 4)=D x+1 at h0
    change e (1:Fin 4)=0 at h1
    change e (2:Fin 4)=0 at h2
    change e (3:Fin 4)=1 at h3
    ext i
    fin_cases i <;> simp [trailingMarkerExponent,h0,h1,h2,h3]
  · intro he
    subst e
    simp [trailingMarkerExponent]
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_natural_value_exponential_bound (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ∃ c d : ℕ,∀ x,N x≤2^polyBound c d x.length := by
  obtain ⟨c,d,hSize⟩ := hN.polyBounded_length.exists_le
  refine ⟨c,d,?_⟩
  intro x
  have hBits : (N x).bits.length≤polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hSize x
  exact (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hBits)).le
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def supportPolynomialShadow {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) ℚ :=
  ∑ e∈p.support,MvPolynomial.monomial e 1
open Classical in
lemma support_polynomial_shadow_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (supportPolynomialShadow p).coeff e=if p.coeff e=0 then 0 else 1 := by
  classical
  unfold supportPolynomialShadow
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [MvPolynomial.mem_support_iff]
  by_cases h:p.coeff e=0 <;> simp [h]
lemma support_polynomial_shadow_support {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : (supportPolynomialShadow p).support=p.support := by
  classical
  ext e
  rw [MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,support_polynomial_shadow_coeff]
  by_cases h:p.coeff e=0 <;> simp [h]
lemma support_polynomial_shadow_degree {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : (supportPolynomialShadow p).totalDegree=p.totalDegree := by
  classical
  simp only [MvPolynomial.totalDegree,support_polynomial_shadow_support]
lemma support_polynomial_shadow_nonzero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (hp:p≠0) : supportPolynomialShadow p≠0 := by
  intro h
  have hs:=support_polynomial_shadow_support p
  rw [h,MvPolynomial.support_zero] at hs
  exact hp (MvPolynomial.support_eq_empty.mp hs.symm)
lemma support_polynomial_shadow_trailing {K : Type} [CommRing K] {n : ℕ}
    (order : List (Fin n)) (horder:order.Nodup) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.eval (fun _=>(0:K)) (nestedTrailing order p)=0 ↔
      MvPolynomial.eval (fun _=>(0:ℚ)) (nestedTrailing order (supportPolynomialShadow p))=0 := by
  apply trailing_zero_support_invariant order horder
  intro e
  rw [support_polynomial_shadow_coeff]
  by_cases h:p.coeff e=0 <;> simp [h]
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma zero_inclusive_varying_field_trailing_test_in_ch_proof
    (K : Word → Type) [∀ x,CommRing (K x)]
    (R : ∀ x,MvPolynomial (Fin 4) (K x)) (D : Word → ℕ)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hRD : ∀ x,(R x).totalDegree≤D x)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e,Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e=0) :
    ∃ L : Language,InCountingHierarchy L ∧ ∀ x,L x ↔
      MvPolynomial.eval (fun _ => (0:K x)) (nestedTrailing [0,1,2] (R x))=0 := by
  classical
  let S : Word → MvPolynomial (Fin 4) ℚ := fun x => supportPolynomialShadow (R x)
  let Q := fun x => S x+MvPolynomial.monomial (trailingMarkerExponent (D x)) 1
  have hSD (x) : (S x).totalDegree≤D x :=
    (support_polynomial_shadow_degree (R x)).le.trans (hRD x)
  have hQN (x) : Q x≠0 := trailing_marker_nonzero (S x) (D x) (hSD x)
  have hQD0 (x) : (Q x).totalDegree≤D x+2 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (hSD x).trans (by omega)
    · apply (MvPolynomial.totalDegree_monomial_le _ _).trans
      change (trailingMarkerExponent (D x)).degree≤D x+2
      simp only [trailingMarkerExponent,map_add,Finsupp.degree_single]
      omega
  obtain ⟨c,d,hBound⟩ := native_natural_value_exponential_bound (fun x => D x+2)
    (binary_add' hD (const 2))
  have hQD (x) : (Q x).totalDegree≤2^polyBound c d x.length := (hQD0 x).trans (hBound x)
  let M : Language := fun w => trailingMarkerQuery D w=true
  have hM : InCountingHierarchy M := native_bool_language_in_ch _ (native_trailing_marker_query D hD)
  let ZQ : Language := fun w => Z w ∧ ¬M w
  have hZQ : InCountingHierarchy ZQ := counting_hierarchy_intersection _ _ hZ hM.complement_general
  have hZeroQ (x) (e : Fin 4 →₀ ℕ) : ZQ (coefficientQuery x e .numerator 0) ↔ (Q x).coeff e=0 := by
    change (Z (coefficientQuery x e .numerator 0) ∧ ¬trailingMarkerQuery D (coefficientQuery x e .numerator 0)=true) ↔ _
    rw [hZero,trailing_marker_query_code]
    change ((R x).coeff e=0 ∧ e≠trailingMarkerExponent (D x)) ↔
      (S x+MvPolynomial.monomial (trailingMarkerExponent (D x)) 1).coeff e=0
    rw [MvPolynomial.coeff_add,MvPolynomial.coeff_monomial]
    by_cases he : e=trailingMarkerExponent (D x)
    · subst e
      rw [if_pos rfl,trailing_marker_outside (S x) (D x) (hSD x)]
      simp
    · rw [if_neg (Ne.symm he),add_zero]
      change ((R x).coeff e=0 ∧ _) ↔ (supportPolynomialShadow (R x)).coeff e=0
      rw [support_polynomial_shadow_coeff]
      by_cases hz : (R x).coeff e=0 <;> simp [hz,he]
  obtain ⟨L,hL,hTest⟩ := characteristic_free_trailing_test_in_ch Q c d hQN hQD ZQ hZQ hZeroQ
  refine ⟨L,hL,?_⟩
  intro x
  exact (hTest x).trans ((trailing_marker_preserves_test (S x) (D x) (hSD x)).trans
    (support_polynomial_shadow_trailing [0,1,2] (by decide) (R x)).symm)
end APSCounting893.Main
end Component_31

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (K : Word → Type) [∀ x,CommRing (K x)]
    (R : ∀ x,MvPolynomial (Fin 4) (K x)) (D : Word → ℕ)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hRD : ∀ x,(R x).totalDegree≤D x)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e,Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e=0) :
    ∃ L : Language,InCountingHierarchy L ∧ ∀ x,L x ↔
      MvPolynomial.eval (fun _ => (0:K x)) (nestedTrailing [0,1,2] (R x))=0 := by
  exact zero_inclusive_varying_field_trailing_test_in_ch_proof K R D hD hRD Z hZ hZero

