-- Prove2me | solution 1 for APSCounting893.Main.uniform_division_removal_circuit_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T12:59:25.237877+00:00
-- url     : https://prove2.me/submissions/b9bb7164-8c4b-4f8f-9f05-1dbf96eebf3c

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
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
end Component_22

section Component_23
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
end Component_23

section Component_24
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
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationPrefix (w : Word) : Word :=
  w.take (w.length-(coefficientPresentationRest w).length)
lemma native_coefficient_presentation_prefix :
    ComputableTidilyInPolyTime coefficientPresentationPrefix encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hLen := unary_to_binary.comp length_bits
  have hRestLen := unary_to_binary.comp (length_bits.comp native_coefficient_presentation_rest)
  have hCount := binary_sub' hLen hRestLen
  have hUnary := binary_to_unary_bounded hCount length_bits
    (fun w => Nat.sub_le w.length (coefficientPresentationRest w).length)
  exact bitsTakeWithInput hi hUnary
lemma coefficient_presentation_prefix_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationPrefix (P.encode++rest)=P.encode := by
  rw [coefficientPresentationPrefix,coefficient_presentation_rest_code]
  simp only [List.length_append,Nat.add_sub_cancel_right,List.take_left]
end APSCounting893.Main
end Component_25

section Component_26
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
end Component_26

section Component_27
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
end Component_27

section Component_28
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
end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
def rawUnitScalar : List RawRational := [((false,1),1)]
def rawCompileFractionGate (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    List FullRawGate × (ℕ × ℕ) :=
  let A := wires[g.2.1]?.getD (0,0)
  let B := wires[g.2.2.1]?.getD (0,0)
  if g.1=0 then (gs++[fullRawVariable g.2.1],(gs.length,0)) else
  if g.1=1 then (gs++[fullRawConstant g.2.2.2],(gs.length,0)) else
  if g.1=2 then
    (gs++[fullRawOperation 4 (A.1,B.2),fullRawOperation 4 (B.1,A.2),
      fullRawOperation 2 (gs.length,gs.length+1),fullRawOperation 4 (A.2,B.2)],
      (gs.length+2,gs.length+3)) else
  if g.1=3 then
    (gs++[fullRawOperation 4 (A.1,B.2),fullRawOperation 4 (B.1,A.2),
      fullRawOperation 3 (gs.length,gs.length+1),fullRawOperation 4 (A.2,B.2)],
      (gs.length+2,gs.length+3)) else
  if g.1=4 then
    (gs++[fullRawOperation 4 (A.1,B.1),fullRawOperation 4 (A.2,B.2)],
      (gs.length,gs.length+1)) else
    (gs++[fullRawOperation 4 (A.1,B.2),fullRawOperation 4 (A.2,B.1)],
      (gs.length,gs.length+1))
def rawCompileFractionGates (input : List FullRawGate) (gs : List FullRawGate)
    (wires : List (ℕ × ℕ)) : List FullRawGate × List (ℕ × ℕ) :=
  input.foldl (fun state g =>
    let next := rawCompileFractionGate state.1 state.2 g
    (next.1,state.2++[next.2])) (gs,wires)
def rawCompileWireProduct : List ℕ → List FullRawGate → ℕ → List FullRawGate × ℕ
  | [],gs,a => (gs,a)
  | b::rest,gs,a => rawCompileWireProduct rest (gs++[fullRawOperation 4 (a,b)]) gs.length
def rawCompileCommonNumerators (all : List (ℕ × ℕ)) :
    List (ℕ × (ℕ × ℕ)) → List FullRawGate → List FullRawGate × List ℕ
  | [],gs => (gs,[])
  | (j,p)::rest,gs =>
    let next := rawCompileWireProduct ((all.eraseIdx j).map Prod.snd) gs p.1
    let tail := rawCompileCommonNumerators all rest next.1
    (tail.1,next.2::tail.2)
def rawCommonDenominatorCircuit (C : FullRawCircuit) : FullRawCircuit :=
  let data := rawCompileFractionGates C.2.1 [fullRawConstant rawUnitScalar] []
  let selected := C.2.2.map (fun o => data.2[o]?.getD (0,0))
  let common := rawCompileWireProduct (selected.map Prod.snd) data.1 0
  let nums := rawCompileCommonNumerators selected (selected.zipIdx.map (fun q => (q.2,q.1))) common.1
  (C.1,(nums.1,common.2::nums.2))
def rawShiftGateVariable (g : FullRawGate) : FullRawGate :=
  if g.1=0 then fullRawVariable (g.2.1+1) else g
def rawCompileScaleOutputs (u : ℕ) :
    List ℕ → List FullRawGate → List FullRawGate × List ℕ
  | [],gs => (gs,[])
  | o::outputs,gs =>
    let tail := rawCompileScaleOutputs u outputs (gs++[fullRawOperation 4 (u,o)])
    (tail.1,gs.length::tail.2)
def rawWithDenominatorVariable (B : FullRawCircuit) : FullRawCircuit :=
  let gs := B.2.1.map rawShiftGateVariable
  let initial := gs++[fullRawVariable 0,fullRawConstant rawUnitScalar,
    fullRawOperation 4 (gs.length,B.2.2.headD 0),
    fullRawOperation 3 (gs.length+2,gs.length+1)]
  let tail := rawCompileScaleOutputs gs.length B.2.2.tail initial
  (B.1+1,(tail.1,(gs.length+3)::tail.2))
def rawDivisionRemovedCircuit (C : FullRawCircuit) : FullRawCircuit :=
  rawWithDenominatorVariable (rawCommonDenominatorCircuit C)
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma raw_compile_fraction_gate_typed {n : ℕ} (gs : List (ArithmeticGate n))
    (wires : List (ℕ × ℕ)) (g : ArithmeticGate n) :
    rawCompileFractionGate (gs.map ArithmeticGate.fullRaw) wires g.fullRaw=
      ((compileFractionGate gs wires g).1.map ArithmeticGate.fullRaw,
        (compileFractionGate gs wires g).2) := by
  cases g <;> simp [rawCompileFractionGate,compileFractionGate,ArithmeticGate.fullRaw,
    fullRawVariable,fullRawConstant,fullRawOperation,List.map_append]
lemma raw_compile_fraction_gates_typed {n : ℕ} (input gs : List (ArithmeticGate n))
    (wires : List (ℕ × ℕ)) :
    rawCompileFractionGates (input.map ArithmeticGate.fullRaw) (gs.map ArithmeticGate.fullRaw) wires=
      ((compileFractionGates input gs wires).1.map ArithmeticGate.fullRaw,
        (compileFractionGates input gs wires).2) := by
  induction input generalizing gs wires with
  | nil => rfl
  | cons g input ih =>
    change rawCompileFractionGates (input.map ArithmeticGate.fullRaw)
      (rawCompileFractionGate (gs.map ArithmeticGate.fullRaw) wires g.fullRaw).1
      (wires++[(rawCompileFractionGate (gs.map ArithmeticGate.fullRaw) wires g.fullRaw).2])=_
    rw [raw_compile_fraction_gate_typed]
    exact ih (compileFractionGate gs wires g).1 (wires++[(compileFractionGate gs wires g).2])
lemma raw_unit_scalar_typed :
    ([1] : List ℚ).map rationalEncodingData=rawUnitScalar := by
  simp [rationalEncodingData,rawUnitScalar]
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma raw_compile_wire_product_typed {n : ℕ} (factors : List ℕ)
    (gs : List (ArithmeticGate n)) (a : ℕ) :
    rawCompileWireProduct factors (gs.map ArithmeticGate.fullRaw) a=
      ((compileWireProduct factors gs a).1.map ArithmeticGate.fullRaw,
        (compileWireProduct factors gs a).2) := by
  induction factors generalizing gs a with
  | nil => rfl
  | cons b factors ih =>
    have h := ih (gs++[.mul a b]) gs.length
    simp only [List.map_append,List.map_singleton,ArithmeticGate.fullRaw] at h
    simpa only [rawCompileWireProduct,compileWireProduct,List.length_map] using h
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma raw_compile_common_numerators_typed {n : ℕ} (all : List (ℕ × ℕ))
    (inputs : List (ℕ × (ℕ × ℕ))) (gs : List (ArithmeticGate n)) :
    rawCompileCommonNumerators all inputs (gs.map ArithmeticGate.fullRaw)=
      ((compileCommonNumerators all inputs gs).1.map ArithmeticGate.fullRaw,
        (compileCommonNumerators all inputs gs).2) := by
  induction inputs generalizing gs with
  | nil => rfl
  | cons p inputs ih =>
    dsimp only [rawCompileCommonNumerators,compileCommonNumerators]
    rw [raw_compile_wire_product_typed,ih]
lemma raw_common_denominator_circuit_typed {n : ℕ} (C : ArithmeticCircuit n) :
    rawCommonDenominatorCircuit C.fullRaw=(commonDenominatorCircuit C).fullRaw := by
  have hInitCode : ([ArithmeticGate.constant [1]] : List (ArithmeticGate n)).map ArithmeticGate.fullRaw=
      [fullRawConstant rawUnitScalar] := by
    change [fullRawConstant (([1] : List ℚ).map rationalEncodingData)]=_
    rw [raw_unit_scalar_typed]
  have hInit := raw_compile_fraction_gates_typed C.gates [.constant [1]] []
  rw [hInitCode] at hInit
  simp only [rawCommonDenominatorCircuit,commonDenominatorCircuit,ArithmeticCircuit.fullRaw]
  rw [hInit]
  dsimp only
  rw [raw_compile_wire_product_typed]
  dsimp only
  rw [raw_compile_common_numerators_typed]
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma raw_shift_gate_variable_typed {n : ℕ} (g : ArithmeticGate n) :
    rawShiftGateVariable g.fullRaw=(g.mapVariables Fin.succ).fullRaw := by
  cases g <;> simp [rawShiftGateVariable,ArithmeticGate.fullRaw,ArithmeticGate.mapVariables,
    fullRawVariable,fullRawConstant,fullRawOperation,Fin.val_succ]
lemma raw_compile_scale_outputs_typed {n : ℕ} (u : ℕ) (outputs : List ℕ)
    (gs : List (ArithmeticGate n)) :
    rawCompileScaleOutputs u outputs (gs.map ArithmeticGate.fullRaw)=
      ((compileScaleOutputs u outputs gs).1.map ArithmeticGate.fullRaw,
        (compileScaleOutputs u outputs gs).2) := by
  induction outputs generalizing gs with
  | nil => rfl
  | cons o outputs ih =>
    have h := ih (gs++[.mul u o])
    simp only [List.map_append,List.map_singleton,ArithmeticGate.fullRaw] at h
    simp only [rawCompileScaleOutputs,compileScaleOutputs,List.length_map]
    rw [h]
lemma raw_with_denominator_variable_typed {n : ℕ} (B : ArithmeticCircuit n) :
    rawWithDenominatorVariable B.fullRaw=B.withDenominatorVariable.fullRaw := by
  let gs := B.gates.map (ArithmeticGate.mapVariables Fin.succ)
  have hShift : (B.gates.map ArithmeticGate.fullRaw).map rawShiftGateVariable=
      gs.map ArithmeticGate.fullRaw := by
    simp only [gs,List.map_map]
    exact congrArg (fun f : ArithmeticGate n → FullRawGate => B.gates.map f)
      (funext raw_shift_gate_variable_typed)
  let initial := gs++[ArithmeticGate.variable 0,.constant [1],.mul gs.length (B.outputs.headD 0),
    .sub (gs.length+2) (gs.length+1)]
  have hInitial : initial.map ArithmeticGate.fullRaw=
      gs.map ArithmeticGate.fullRaw++[fullRawVariable 0,fullRawConstant rawUnitScalar,
        fullRawOperation 4 (gs.length,B.outputs.headD 0),
        fullRawOperation 3 (gs.length+2,gs.length+1)] := by
    simp [initial,List.map_append,ArithmeticGate.fullRaw,rawUnitScalar,rationalEncodingData]
  simp only [rawWithDenominatorVariable,ArithmeticCircuit.fullRaw]
  rw [hShift]
  simp only [List.length_map]
  rw [←hInitial,raw_compile_scale_outputs_typed]
  rfl
lemma raw_division_removed_circuit_typed {n : ℕ} (C : ArithmeticCircuit n) :
    rawDivisionRemovedCircuit C.fullRaw=(divisionRemovedCircuit C).fullRaw := by
  unfold rawDivisionRemovedCircuit divisionRemovedCircuit
  rw [raw_common_denominator_circuit_typed,raw_with_denominator_variable_typed]
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawDivisionTaggedParts (x : Word) : Word × FullRawCircuit :=
  let w := x.drop 1
  (coefficientPresentationPrefix w,
    ((decodeAllRawCircuit (coefficientPresentationRest w)).getD ((0,([],[])),[])).1)
def divisionRemovalWordConverter (x : Word) : Word :=
  let parts := rawDivisionTaggedParts x
  [false]++parts.1++fullRawCircuitWord (rawDivisionRemovedCircuit parts.2)
lemma native_raw_division_tagged_parts :
    ComputableTidilyInPolyTime rawDivisionTaggedParts encBits
      (encPair encBits encFullRawCircuit) := by
  have hWord := bitsDropWithInput (id' (encIn:=encBits)) (const (1 : ℕ))
  have hPrefix := native_coefficient_presentation_prefix.comp hWord
  have hRest := native_coefficient_presentation_rest.comp hWord
  have hData := (optionGetDWithInput (native_decode_all_raw_circuit.comp hRest)
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  exact hPrefix.prod hData
lemma raw_division_tagged_parts_code (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) :
    rawDivisionTaggedParts ([false]++P.encode++C.encode)=(P.encode,C.fullRaw) := by
  simp only [rawDivisionTaggedParts,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  rw [coefficient_presentation_prefix_code,coefficient_presentation_rest_code]
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  rw [hDecode]
  rfl
lemma division_removal_word_converter_code (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) :
    divisionRemovalWordConverter ([false]++P.encode++C.encode)=
      [false]++P.encode++(divisionRemovedCircuit C).encode := by
  unfold divisionRemovalWordConverter
  rw [raw_division_tagged_parts_code]
  dsimp only
  rw [raw_division_removed_circuit_typed,full_raw_circuit_word_typed]
lemma native_division_removal_word_converter
    (hRaw : ComputableTidilyInPolyTime rawDivisionRemovedCircuit encFullRawCircuit encFullRawCircuit) :
    ComputableTidilyInPolyTime divisionRemovalWordConverter encBits encBits := by
  have hPrefix := native_raw_division_tagged_parts.fst'
  have hC := hRaw.comp native_raw_division_tagged_parts.snd'
  exact bitsAppend (bitsAppend (const [false]) hPrefix) (native_full_raw_circuit_word.comp hC)
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawFractionBuildState := List FullRawGate × List (ℕ × ℕ)
def encRawFractionBuildState : RawFractionBuildState ↪ Word :=
  encPair (encList encFullRawGate) (encList (encPair encNat encNat))
lemma native_raw_compile_fraction_gate :
    ComputableTidilyInPolyTime
      (fun q : RawFractionBuildState × FullRawGate => rawCompileFractionGate q.1.1 q.1.2 q.2)
      (encPair encRawFractionBuildState encFullRawGate)
      (encPair (encList encFullRawGate) (encPair encNat encNat)) := by
  have hi := id' (encIn := encPair encRawFractionBuildState encFullRawGate)
  have hGs := hi.fst'.fst'
  have hWs := hi.fst'.snd'
  have hG := hi.snd'
  have hTag := hG.fst'
  have hA := listGetD_binary (encA := encPair encNat encNat) ((0,0) : ℕ × ℕ) hWs hG.snd'.fst'
  have hB := listGetD_binary (encA := encPair encNat encNat) ((0,0) : ℕ × ℕ) hWs hG.snd'.snd'.fst'
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  have hK1 := binary_add' hK (const 1)
  have hK2 := binary_add' hK (const 2)
  have hK3 := binary_add' hK (const 3)
  have hVar := native_full_raw_variable.comp hG.snd'.fst'
  have hConst := native_full_raw_constant.comp hG.snd'.snd'.snd'
  have h0 := (listAppend' hGs (cons' hVar (const []))).prod (hK.prod (const (encMid := encNat) 0))
  have h1 := (listAppend' hGs (cons' hConst (const []))).prod (hK.prod (const (encMid := encNat) 0))
  have hAD := native_full_raw_operation.comp ((const 4).prod (hA.fst'.prod hB.snd'))
  have hCB := native_full_raw_operation.comp ((const 4).prod (hB.fst'.prod hA.snd'))
  have hBD := native_full_raw_operation.comp ((const 4).prod (hA.snd'.prod hB.snd'))
  have hAC := native_full_raw_operation.comp ((const 4).prod (hA.fst'.prod hB.fst'))
  have hBC := native_full_raw_operation.comp ((const 4).prod (hA.snd'.prod hB.fst'))
  have hAdd := native_full_raw_operation.comp ((const 2).prod (hK.prod hK1))
  have hSub := native_full_raw_operation.comp ((const 3).prod (hK.prod hK1))
  have h2 := (listAppend' hGs
    (cons' hAD (cons' hCB (cons' hAdd (cons' hBD (const [])))))).prod (hK2.prod hK3)
  have h3 := (listAppend' hGs
    (cons' hAD (cons' hCB (cons' hSub (cons' hBD (const [])))))).prod (hK2.prod hK3)
  have h4 := (listAppend' hGs (cons' hAC (cons' hBD (const [])))).prod (hK.prod hK1)
  have h5 := (listAppend' hGs (cons' hAD (cons' hBC (const [])))).prod (hK.prod hK1)
  have h := ite_decide (decide_eq' hTag (const 0)) h0
    (ite_decide (decide_eq' hTag (const 1)) h1
      (ite_decide (decide_eq' hTag (const 2)) h2
        (ite_decide (decide_eq' hTag (const 3)) h3
          (ite_decide (decide_eq' hTag (const 4)) h4 h5))))
  apply h.of_enc_eq
  intro q
  simp only [List.getD_eq_getElem?_getD]
  rfl
lemma native_raw_fraction_step :
    ComputableTidilyInPolyTime (fun q : RawFractionBuildState × FullRawGate =>
      let next := rawCompileFractionGate q.1.1 q.1.2 q.2
      (next.1,q.1.2++[next.2]))
      (encPair encRawFractionBuildState encFullRawGate) encRawFractionBuildState := by
  have hi := id' (encIn := encPair encRawFractionBuildState encFullRawGate)
  exact native_raw_compile_fraction_gate.fst'.prod
    (listAppend' hi.fst'.snd' (cons' native_raw_compile_fraction_gate.snd' (const [])))
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
def rawFractionStateStep (s : RawFractionBuildState) (g : FullRawGate) : RawFractionBuildState :=
  let next := rawCompileFractionGate s.1 s.2 g
  (next.1,s.2++[next.2])
def rawFractionInitialState : RawFractionBuildState :=
  ([fullRawConstant rawUnitScalar],[])
def rawFractionWireBound (s : RawFractionBuildState) : Prop :=
  ∀ w∈s.2,w.1 ≤ s.1.length ∧ w.2 ≤ s.1.length
lemma raw_fraction_gate_count (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    (rawCompileFractionGate gs wires g).1.length ≤ gs.length+4 ∧
      gs.length ≤ (rawCompileFractionGate gs wires g).1.length := by
  unfold rawCompileFractionGate
  split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
lemma raw_fraction_gate_prefix (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    gs <+: (rawCompileFractionGate gs wires g).1 := by
  unfold rawCompileFractionGate
  split_ifs <;> exact List.prefix_append _ _
lemma raw_fraction_gate_result_wires (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    (rawCompileFractionGate gs wires g).2.1 ≤ (rawCompileFractionGate gs wires g).1.length ∧
      (rawCompileFractionGate gs wires g).2.2 ≤ (rawCompileFractionGate gs wires g).1.length := by
  unfold rawCompileFractionGate
  split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;>
    constructor <;> omega
lemma raw_fraction_lookup_bound (wires : List (ℕ × ℕ)) (k i : ℕ)
    (h : ∀ w∈wires,w.1 ≤ k ∧ w.2 ≤ k) :
    (wires[i]?.getD (0,0)).1 ≤ k ∧ (wires[i]?.getD (0,0)).2 ≤ k := by
  cases hi : wires[i]? with
  | none => simp [hi]
  | some w => simpa only [hi,Option.getD_some] using h w (List.mem_of_getElem? hi)
lemma raw_fraction_step_wire_bound (s : RawFractionBuildState) (g : FullRawGate)
    (h : rawFractionWireBound s) : rawFractionWireBound (rawFractionStateStep s g) := by
  intro w hw
  change w∈s.2++[(rawCompileFractionGate s.1 s.2 g).2] at hw
  rcases List.mem_append.mp hw with hw|hw
  · have hOld := h w hw
    have hMono := (raw_fraction_gate_count s.1 s.2 g).2
    exact ⟨hOld.1.trans hMono,hOld.2.trans hMono⟩
  · have he := List.mem_singleton.mp hw
    subst w
    exact raw_fraction_gate_result_wires s.1 s.2 g
end APSCounting893.Main
end Component_36

section Component_37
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
end Component_37

section Component_38
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseInstruction := ℕ × (ℕ × (List RawRational × Bool))
def encRawSparseInstruction : RawSparseInstruction ↪ Word :=
  encPair encNat (encPair encNat (encPair (encList encFullRawRational) encBool))
def rawSparseBeginOutput : RawSparseInstruction := (0,(0,([],false)))
def rawSparseBeginTerm (cs : List RawRational) : RawSparseInstruction := (1,(0,(cs,false)))
def rawSparseBeginVariable (i : ℕ) : RawSparseInstruction := (2,(i,([],false)))
def rawSparseExponentBit (b : Bool) : RawSparseInstruction := (3,(0,([],b)))
def rawSparseFinishTerm : RawSparseInstruction := (4,(0,([],false)))
def rawSparseFinishOutput : RawSparseInstruction := (5,(0,([],false)))
def rawSparseVariableInstructions (p : ℕ × ℕ) : List RawSparseInstruction :=
  rawSparseBeginVariable p.2 :: p.1.bits.map rawSparseExponentBit
def rawSparseTermInstructions (t : RawSparseTerm) : List RawSparseInstruction :=
  rawSparseBeginTerm t.1 ::
    ((t.2.zipIdx.flatMap rawSparseVariableInstructions)++[rawSparseFinishTerm])
def rawSparseOutputInstructions (terms : List RawSparseTerm) : List RawSparseInstruction :=
  rawSparseBeginOutput::((terms.flatMap rawSparseTermInstructions)++[rawSparseFinishOutput])
def rawSparseSystemInstructions (S : RawSparseSystem) : List RawSparseInstruction :=
  S.flatMap rawSparseOutputInstructions
abbrev RawSparseBuildState := List FullRawGate × (ℕ × (ℕ × (ℕ × List ℕ)))
def encRawSparseBuildState : RawSparseBuildState ↪ Word :=
  encPair (encList encFullRawGate) (encPair encNat (encPair encNat (encPair encNat (encList encNat))))
def rawSparseInitialState : RawSparseBuildState := ([],(0,(0,(0,[]))))
def rawSparseInstructionStep (state : RawSparseBuildState) (i : RawSparseInstruction) :
    RawSparseBuildState :=
  let gs := state.1
  let sumWire := state.2.1
  let termWire := state.2.2.1
  let baseWire := state.2.2.2.1
  let outputs := state.2.2.2.2
  let k := gs.length
  if i.1=0 then (gs++[fullRawConstant []],(k,(termWire,(baseWire,outputs))))
  else if i.1=1 then (gs++[fullRawConstant i.2.2.1],(sumWire,(k,(baseWire,outputs))))
  else if i.1=2 then (gs++[fullRawVariable i.2.1],(sumWire,(termWire,(k,outputs))))
  else if i.1=3 then
    let next := if i.2.2.2 then gs++[fullRawOperation 4 (termWire,baseWire)] else gs
    let termWire' := if i.2.2.2 then k else termWire
    (next++[fullRawOperation 4 (baseWire,baseWire)],(sumWire,(termWire',(next.length,outputs))))
  else if i.1=4 then (gs++[fullRawOperation 2 (sumWire,termWire)],(k,(termWire,(baseWire,outputs))))
  else if i.1=5 then (gs,(sumWire,(termWire,(baseWire,outputs++[sumWire]))))
  else state
def rawSparseInstructionRun (instructions : List RawSparseInstruction) : RawSparseBuildState :=
  instructions.foldl rawSparseInstructionStep rawSparseInitialState
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_sparse_bits_length_le_self (n : ℕ) : n.bits.length ≤ n := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))
lemma full_raw_gate_encoded_length (g : FullRawGate) :
    (encFullRawGate g).length=
      2*g.1.bits.length+1+(2*g.2.1.bits.length+1+
        (2*g.2.2.1.bits.length+1+(encList encFullRawRational g.2.2.2).length)) := by
  simp only [encFullRawGate,encPair_apply,List.length_append,length_frame,encNat_apply]
lemma raw_sparse_instruction_payload_bounds (i : RawSparseInstruction) (N : ℕ)
    (h : (encRawSparseInstruction i).length ≤ N) :
    i.2.1.bits.length ≤ N ∧ (encList encFullRawRational i.2.2.1).length ≤ N := by
  simp only [encRawSparseInstruction,encPair_apply,List.length_append,length_frame,
    encNat_apply,encBool_apply,List.length_singleton] at h
  constructor <;> omega
lemma full_raw_constant_frame_bound (cs : List RawRational) (N : ℕ)
    (h : (encList encFullRawRational cs).length ≤ N) :
    (frame (encFullRawGate (fullRawConstant cs))).length ≤ 32*(N+1) := by
  simp only [length_frame,full_raw_gate_encoded_length,fullRawConstant,encList_nil]
  have h0 : (0 : ℕ).bits.length=0 := by decide
  have h1 : (1 : ℕ).bits.length=1 := by decide
  simp only [h0,h1]
  omega
lemma full_raw_variable_frame_bound (i N : ℕ) (h : i.bits.length ≤ N) :
    (frame (encFullRawGate (fullRawVariable i))).length ≤ 32*(N+1) := by
  simp only [length_frame,full_raw_gate_encoded_length,fullRawVariable,encList_nil,List.length_nil]
  have h0 : (0 : ℕ).bits.length=0 := by decide
  simp only [h0]
  omega
lemma full_raw_operation_frame_bound (tag a b N : ℕ) (ht : tag ≤ 4)
    (ha : a ≤ 2*N) (hb : b ≤ 2*N) :
    (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 32*(N+1) := by
  have haBits := (raw_sparse_bits_length_le_self a).trans ha
  have hbBits := (raw_sparse_bits_length_le_self b).trans hb
  have htBits : tag.bits.length ≤ 3 := by
    have hh : tag < 2^3 := by omega
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hh
  simp only [length_frame,full_raw_gate_encoded_length,fullRawOperation,encList_nil,List.length_nil]
  omega
lemma member_encoded_length_le {α : Type} (enc : α ↪ Word) (xs : List α) (a : α)
    (ha : a∈xs) : (enc a).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [encList_cons,List.length_append,length_frame]
      omega
    · have h := ih ha
      simp only [encList_cons,List.length_append,length_frame]
      omega
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_fraction_gate_payload_bounds (g : FullRawGate) (N : ℕ)
    (h : (encFullRawGate g).length ≤ N) :
    g.2.1.bits.length ≤ N ∧ (encList encFullRawRational g.2.2.2).length ≤ N := by
  rw [full_raw_gate_encoded_length] at h
  constructor <;> omega
lemma raw_fraction_gate_encoding_growth (s : RawFractionBuildState) (g : FullRawGate)
    (N : ℕ) (hWire : rawFractionWireBound s) (hCount : s.1.length ≤ 1+4*N)
    (hGate : (encFullRawGate g).length ≤ N) :
    (encList encFullRawGate (rawCompileFractionGate s.1 s.2 g).1).length ≤
      (encList encFullRawGate s.1).length+512*(N+1) := by
  let A := s.2[g.2.1]?.getD (0,0)
  let B := s.2[g.2.2.1]?.getD (0,0)
  have hA : A.1 ≤ s.1.length ∧ A.2 ≤ s.1.length :=
    raw_fraction_lookup_bound s.2 s.1.length g.2.1 hWire
  have hB : B.1 ≤ s.1.length ∧ B.2 ≤ s.1.length :=
    raw_fraction_lookup_bound s.2 s.1.length g.2.2.1 hWire
  have hOp (tag a b : ℕ) (ht : tag ≤ 4)
      (ha : a ≤ s.1.length+1) (hb : b ≤ s.1.length+1) :
      (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 128*(N+1) := by
    have ha' : a ≤ 2*(3*(N+1)) := by omega
    have hb' : b ≤ 2*(3*(N+1)) := by omega
    have h := full_raw_operation_frame_bound tag a b (3*(N+1)) ht ha' hb'
    omega
  have hAD := hOp 4 A.1 B.2 (by decide) (by omega) (by omega)
  have hCB := hOp 4 B.1 A.2 (by decide) (by omega) (by omega)
  have hBD := hOp 4 A.2 B.2 (by decide) (by omega) (by omega)
  have hAC := hOp 4 A.1 B.1 (by decide) (by omega) (by omega)
  have hBC := hOp 4 A.2 B.1 (by decide) (by omega) (by omega)
  have hAdd := hOp 2 s.1.length (s.1.length+1) (by decide) (by omega) (by omega)
  have hSub := hOp 3 s.1.length (s.1.length+1) (by decide) (by omega) (by omega)
  have hPayload := raw_fraction_gate_payload_bounds g N hGate
  have hVar := full_raw_variable_frame_bound g.2.1 N hPayload.1
  have hConst := full_raw_constant_frame_bound g.2.2.2 N hPayload.2
  unfold rawCompileFractionGate
  split_ifs <;> simp_all only [A,B,encList_append,encList_cons,encList_nil,
    List.length_append,List.length_nil] <;> omega
lemma raw_fraction_step_table_growth (s : RawFractionBuildState) (g : FullRawGate)
    (N : ℕ) (hCount : s.1.length ≤ 1+4*N) :
    (encList (encPair encNat encNat) (rawFractionStateStep s g).2).length ≤
      (encList (encPair encNat encNat) s.2).length+64*(N+1) := by
  let p := (rawCompileFractionGate s.1 s.2 g).2
  have hP := raw_fraction_gate_result_wires s.1 s.2 g
  have hNewCount := (raw_fraction_gate_count s.1 s.2 g).1
  have ha : p.1 ≤ 5+4*N := by dsimp only [p];omega
  have hb : p.2 ≤ 5+4*N := by dsimp only [p];omega
  have haBits := (raw_sparse_bits_length_le_self p.1).trans ha
  have hbBits := (raw_sparse_bits_length_le_self p.2).trans hb
  have hFrame : (frame (encPair encNat encNat p)).length ≤ 64*(N+1) := by
    simp only [length_frame,encPair_apply,List.length_append,encNat_apply]
    omega
  change (encList (encPair encNat encNat) (s.2++[p])).length ≤ _
  simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil]
  omega
lemma raw_fraction_state_encoded_length (s : RawFractionBuildState) :
    (encRawFractionBuildState s).length =
      2*(encList encFullRawGate s.1).length+1+(encList (encPair encNat encNat) s.2).length := by
  simp only [encRawFractionBuildState,encPair_apply,List.length_append,length_frame]
lemma raw_fraction_initial_gate_encoding :
    (encList encFullRawGate rawFractionInitialState.1).length ≤ 512 := by decide
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawFractionFoldInvariant (input consumed : List FullRawGate) (s : RawFractionBuildState) : Prop :=
  s.1.length ≤ 1+4*consumed.length ∧ rawFractionWireBound s ∧
    (encList encFullRawGate s.1).length ≤
      512*(consumed.length+1)*((encList encFullRawGate input).length+1) ∧
    (encList (encPair encNat encNat) s.2).length ≤
      64*consumed.length*((encList encFullRawGate input).length+1)
lemma raw_fraction_fold_initial (input : List FullRawGate) :
    rawFractionFoldInvariant input [] rawFractionInitialState := by
  refine ⟨by simp [rawFractionInitialState],by simp [rawFractionWireBound,rawFractionInitialState],?_,?_⟩
  · have h := raw_fraction_initial_gate_encoding
    change _ ≤ 512*(0+1)*((encList encFullRawGate input).length+1)
    omega
  · simp [rawFractionInitialState,encList_nil]
lemma raw_fraction_fold_preserve (input consumed : List FullRawGate)
    (s : RawFractionBuildState) (g : FullRawGate)
    (hPrefix : consumed++[g] <+: input) (hI : rawFractionFoldInvariant input consumed s) :
    rawFractionFoldInvariant input (consumed++[g]) (rawFractionStateStep s g) := by
  rcases hI with ⟨hCount,hWire,hGs,hWs⟩
  let N := (encList encFullRawGate input).length
  have hInput := length_le_length_encList encFullRawGate input
  have hPrefixLength := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hPrefixLength
  have hConsumed : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.1.length ≤ 1+4*N := by omega
  have hMem : g∈input := hPrefix.subset (by simp)
  have hGate : (encFullRawGate g).length ≤ N :=
    member_encoded_length_le encFullRawGate input g hMem
  have hGrowGs := raw_fraction_gate_encoding_growth s g N hWire hCountN hGate
  have hGrowWs := raw_fraction_step_table_growth s g N hCountN
  refine ⟨?_,raw_fraction_step_wire_bound s g hWire,?_,?_⟩
  · have h := (raw_fraction_gate_count s.1 s.2 g).1
    change (rawCompileFractionGate s.1 s.2 g).1.length ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    change (encList encFullRawGate (rawCompileFractionGate s.1 s.2 g).1).length ≤
      512*(consumed.length+1+1)*(N+1)
    calc
      _ ≤ (encList encFullRawGate s.1).length+512*(N+1) := hGrowGs
      _ ≤ 512*(consumed.length+1)*(N+1)+512*(N+1) := Nat.add_le_add_right hGs _
      _ = _ := by ring
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList (encPair encNat encNat) s.2).length+64*(N+1) := hGrowWs
      _ ≤ 64*consumed.length*(N+1)+64*(N+1) := Nat.add_le_add_right hWs _
      _ = 64*(consumed.length+1)*(N+1) := by ring
lemma raw_fraction_fold_encoded_bound (input consumed : List FullRawGate)
    (s : RawFractionBuildState) (hPrefix : consumed <+: input)
    (hI : rawFractionFoldInvariant input consumed s) :
    (encRawFractionBuildState s).length ≤
      4096*((encList encFullRawGate input).length+1)^2 := by
  rcases hI with ⟨hCount,hWire,hGs,hWs⟩
  let N := (encList encFullRawGate input).length
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans (length_le_length_encList encFullRawGate input)
  have hGsScale : 512*(consumed.length+1)*(N+1) ≤ 512*(N+1)*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 512 (Nat.add_le_add_right hc 1))
  have hWsScale : 64*consumed.length*(N+1) ≤ 64*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 64 hc)
  have hGs' := hGs.trans hGsScale
  have hWs' := hWs.trans hWsScale
  rw [raw_fraction_state_encoded_length]
  change _ ≤ 4096*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_fraction_gates :
    ComputableTidilyInPolyTime
      (fun input => rawCompileFractionGates input [fullRawConstant rawUnitScalar] [])
      (encList encFullRawGate) encRawFractionBuildState := by
  have hStep : ComputableTidilyInPolyTime
      (fun q : RawFractionBuildState × FullRawGate => rawFractionStateStep q.1 q.2)
      (encPair encRawFractionBuildState encFullRawGate) encRawFractionBuildState := by
    simpa only [rawFractionStateStep] using native_raw_fraction_step
  have h := foldl_spec (list := id) (init := fun _ : List FullRawGate => rawFractionInitialState)
    (step := rawFractionStateStep) (id' (encIn := encList encFullRawGate))
    (const rawFractionInitialState) hStep rawFractionFoldInvariant
    raw_fraction_fold_initial raw_fraction_fold_preserve
    (PolyBounded.of_forall_le 4096 2 (fun _ => le_rfl)) raw_fraction_fold_encoded_bound
  exact h.1
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawWireProductState := List FullRawGate × ℕ
def encRawWireProductState : RawWireProductState ↪ Word :=
  encPair (encList encFullRawGate) encNat
abbrev RawWireProductInput := List ℕ × RawWireProductState
def encRawWireProductInput : RawWireProductInput ↪ Word :=
  encPair (encList encNat) encRawWireProductState
def rawWireProductStep (s : RawWireProductState) (b : ℕ) : RawWireProductState :=
  (s.1++[fullRawOperation 4 (s.2,b)],s.1.length)
lemma native_raw_wire_product_step :
    ComputableTidilyInPolyTime
      (fun q : RawWireProductState × ℕ => rawWireProductStep q.1 q.2)
      (encPair encRawWireProductState encNat) encRawWireProductState := by
  have hs := fst encRawWireProductState encNat
  have hb := snd encRawWireProductState encNat
  have hGate := native_full_raw_operation.comp ((const 4).prod (hs.snd'.prod hb))
  have hGs := listAppend' hs.fst' (cons' hGate (const []))
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hs.fst')
  exact hGs.prod hK
lemma raw_compile_wire_product_fold (factors : List ℕ) (gs : List FullRawGate) (a : ℕ) :
    rawCompileWireProduct factors gs a=factors.foldl rawWireProductStep (gs,a) := by
  induction factors generalizing gs a with
  | nil => rfl
  | cons b factors ih =>
    exact ih (gs++[fullRawOperation 4 (a,b)]) gs.length
lemma raw_wire_product_input_payload (x : RawWireProductInput) :
    (encList encNat x.1).length ≤ (encRawWireProductInput x).length ∧
      (encList encFullRawGate x.2.1).length ≤ (encRawWireProductInput x).length ∧
      x.2.2.bits.length ≤ (encRawWireProductInput x).length := by
  simp only [encRawWireProductInput,encRawWireProductState,encPair_apply,
    List.length_append,length_frame,encNat_apply]
  constructor
  · omega
  · constructor <;> omega
lemma raw_wire_product_state_encoded_length (s : RawWireProductState) :
    (encRawWireProductState s).length=
      2*(encList encFullRawGate s.1).length+1+s.2.bits.length := by
  simp only [encRawWireProductState,encPair_apply,List.length_append,length_frame,encNat_apply]
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma full_raw_operation_frame_bits_bound (tag a b K : ℕ) (ht : tag ≤ 4)
    (ha : a.bits.length ≤ K) (hb : b.bits.length ≤ K) :
    (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 32*(K+1) := by
  have htBits : tag.bits.length ≤ 3 := by
    have h : tag<2^3 := by omega
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr h
  simp only [length_frame,full_raw_gate_encoded_length,fullRawOperation,encList_nil,List.length_nil]
  omega
lemma raw_wire_product_count (factors : List ℕ) (gs : List FullRawGate) (a : ℕ) :
    (rawCompileWireProduct factors gs a).1.length=gs.length+factors.length := by
  induction factors generalizing gs a with
  | nil => simp [rawCompileWireProduct]
  | cons b factors ih =>
    have h := ih (gs++[fullRawOperation 4 (a,b)]) gs.length
    simp only [List.length_append,List.length_singleton] at h
    change (rawCompileWireProduct factors (gs++[fullRawOperation 4 (a,b)]) gs.length).1.length=_
    simp only [List.length_cons]
    omega
lemma raw_wire_product_encoding_growth (factors : List ℕ) (gs : List FullRawGate) (a K : ℕ)
    (hCount : gs.length+factors.length ≤ K) (hA : a.bits.length ≤ K)
    (hFactors : ∀ b∈factors,b.bits.length ≤ K) :
    (encList encFullRawGate (rawCompileWireProduct factors gs a).1).length ≤
        (encList encFullRawGate gs).length+32*factors.length*(K+1) ∧
      (rawCompileWireProduct factors gs a).2.bits.length ≤ K := by
  induction factors generalizing gs a with
  | nil => simpa only [rawCompileWireProduct,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using
      And.intro (le_refl (encList encFullRawGate gs).length) hA
  | cons b factors ih =>
    have hNewCount : (gs++[fullRawOperation 4 (a,b)]).length+factors.length ≤ K := by
      simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
      omega
    have hNewA : gs.length.bits.length ≤ K :=
      (raw_sparse_bits_length_le_self gs.length).trans (by simp only [List.length_cons] at hCount;omega)
    obtain ⟨hGrow,hBits⟩ := ih (gs++[fullRawOperation 4 (a,b)]) gs.length hNewCount hNewA
      (fun c hc => hFactors c (by simp [hc]))
    have hFrame := full_raw_operation_frame_bits_bound 4 a b K (by decide) hA
      (hFactors b (by simp))
    refine ⟨?_,hBits⟩
    change (encList encFullRawGate (rawCompileWireProduct factors
      (gs++[fullRawOperation 4 (a,b)]) gs.length).1).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil] at hGrow
    simp only [List.length_cons]
    calc
      _ ≤ (encList encFullRawGate gs).length+
          (frame (encFullRawGate (fullRawOperation 4 (a,b)))).length+32*factors.length*(K+1) := by
            simpa only [Nat.add_zero] using hGrow
      _ ≤ (encList encFullRawGate gs).length+32*(K+1)+32*factors.length*(K+1) := by omega
      _ = _ := by ring
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawWireProductFoldInvariant (input : RawWireProductInput) (consumed : List ℕ)
    (s : RawWireProductState) : Prop :=
  s.1.length ≤ input.2.1.length+consumed.length ∧
    s.2.bits.length ≤ 2*((encRawWireProductInput input).length+1) ∧
    (encList encFullRawGate s.1).length ≤ (encList encFullRawGate input.2.1).length+
      128*consumed.length*((encRawWireProductInput input).length+1)
lemma raw_wire_product_fold_initial (input : RawWireProductInput) :
    rawWireProductFoldInvariant input [] input.2 := by
  have h := (raw_wire_product_input_payload input).2.2
  refine ⟨by simp,?_,by simp⟩
  omega
lemma raw_wire_product_fold_preserve (input : RawWireProductInput) (consumed : List ℕ)
    (s : RawWireProductState) (b : ℕ) (hPrefix : consumed++[b] <+: input.1)
    (hI : rawWireProductFoldInvariant input consumed s) :
    rawWireProductFoldInvariant input (consumed++[b]) (rawWireProductStep s b) := by
  rcases hI with ⟨hCount,hAcc,hGs⟩
  let N := (encRawWireProductInput input).length
  rcases raw_wire_product_input_payload input with ⟨hListEnc,hGsEnc,hAccEnc⟩
  have hListLength := (length_le_length_encList encNat input.1).trans hListEnc
  have hGsLength := (length_le_length_encList encFullRawGate input.2.1).trans hGsEnc
  have hConsumed := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hConsumed
  have hc : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.1.length ≤ 2*N := by dsimp only [N];omega
  have hMem : b∈input.1 := hPrefix.subset (by simp)
  have hb := (member_encoded_length_le encNat input.1 b hMem).trans hListEnc
  simp only [encNat_apply] at hb
  have hFrame := full_raw_operation_frame_bits_bound 4 s.2 b (2*(N+1)) (by decide)
    hAcc (by dsimp only [N];omega)
  have hFrame' : (frame (encFullRawGate (fullRawOperation 4 (s.2,b)))).length ≤ 128*(N+1) := by
    omega
  have hNewAcc : s.1.length.bits.length ≤ 2*(N+1) :=
    (raw_sparse_bits_length_le_self s.1.length).trans (by omega)
  refine ⟨?_,hNewAcc,?_⟩
  · change (s.1++[fullRawOperation 4 (s.2,b)]).length ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  · change (encList encFullRawGate (s.1++[fullRawOperation 4 (s.2,b)])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil,
      List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.1).length+128*(N+1) := by omega
      _ ≤ (encList encFullRawGate input.2.1).length+
          128*consumed.length*(N+1)+128*(N+1) := Nat.add_le_add_right hGs _
      _ = (encList encFullRawGate input.2.1).length+
          128*(consumed.length+1)*(N+1) := by ring
lemma raw_wire_product_fold_encoded_bound (input : RawWireProductInput) (consumed : List ℕ)
    (s : RawWireProductState) (hPrefix : consumed <+: input.1)
    (hI : rawWireProductFoldInvariant input consumed s) :
    (encRawWireProductState s).length ≤ 2048*((encRawWireProductInput input).length+1)^2 := by
  rcases hI with ⟨hCount,hAcc,hGs⟩
  let N := (encRawWireProductInput input).length
  have hp := raw_wire_product_input_payload input
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans ((length_le_length_encList encNat input.1).trans hp.1)
  have hScale : 128*consumed.length*(N+1) ≤ 128*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 128 hc)
  have hGsBound : (encList encFullRawGate s.1).length ≤ N+128*N*(N+1) :=
    hGs.trans (Nat.add_le_add hp.2.1 hScale)
  rw [raw_wire_product_state_encoded_length]
  change _ ≤ 2048*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_wire_product :
    ComputableTidilyInPolyTime
      (fun input : RawWireProductInput => rawCompileWireProduct input.1 input.2.1 input.2.2)
      encRawWireProductInput encRawWireProductState := by
  have hList := fst (encList encNat) encRawWireProductState
  have hInit := snd (encList encNat) encRawWireProductState
  have h := foldl_spec (list := fun input : RawWireProductInput => input.1)
    (init := fun input : RawWireProductInput => input.2) (step := rawWireProductStep)
    hList hInit native_raw_wire_product_step rawWireProductFoldInvariant
    raw_wire_product_fold_initial raw_wire_product_fold_preserve
    (PolyBounded.of_forall_le 2048 2 (fun _ => le_rfl)) raw_wire_product_fold_encoded_bound
  apply h.1.of_enc_eq
  intro input
  rw [raw_compile_wire_product_fold]
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def indexedEraseProgram {α : Type} (l : List α) (k i : ℕ) : List α :=
  ((l.zipIdx k).filter (fun q => decide (q.2≠i))).map Prod.fst
lemma indexed_erase_program_cons {α : Type} (a : α) (l : List α) (k i : ℕ) :
    indexedEraseProgram (a::l) k i=
      if k=i then indexedEraseProgram l (k+1) i else a::indexedEraseProgram l (k+1) i := by
  unfold indexedEraseProgram
  by_cases h : k=i <;> simp [List.zipIdx_cons,h]
lemma indexed_erase_program_eq {α : Type} (l : List α) (k i : ℕ) :
    indexedEraseProgram l k i=if i<k then l else l.eraseIdx (i-k) := by
  induction l generalizing k i with
  | nil => simp [indexedEraseProgram]
  | cons a l ih =>
    rw [indexed_erase_program_cons,ih]
    by_cases hLow : i<k
    · have hEq : k≠i := by omega
      have hTail : i<k+1 := by omega
      simp only [if_neg hEq,if_pos hTail,if_pos hLow]
    · by_cases hEq : k=i
      · subst k
        simp
      · have hTail : ¬i<k+1 := by omega
        have hSub : i-k=(i-(k+1))+1 := by omega
        rw [if_neg hEq,if_neg hTail,if_neg hLow,hSub]
        rfl
lemma indexed_erase_program_zero {α : Type} (l : List α) (i : ℕ) :
    indexedEraseProgram l 0 i=l.eraseIdx i := by
  simp [indexed_erase_program_eq]
lemma native_list_eraseIdx_binary {α : Type} (encA : α ↪ Word) :
    ComputableTidilyInPolyTime (fun x : List α × ℕ => x.1.eraseIdx x.2)
      (encPair (encList encA) encNat) (encList encA) := by
  have hi := fst encNat (encPair encA encUnary)
  have hj := unary_to_binary.comp (snd encNat (encPair encA encUnary)).snd'
  have hEq := decide_eq' hj hi
  have hTest : ComputableTidilyInPolyTime
      (fun q : ℕ × (α × ℕ) => decide (q.2.2≠q.1))
      (encPair encNat (encPair encA encUnary)) encBool := by
    have h := decide_eq' hEq (const false)
    apply h.of_enc_eq
    intro q
    by_cases he : q.2.2=q.1 <;> simp [he]
  have hList := fst (encList encA) encNat
  have hIndex := snd (encList encA) encNat
  have hZip := (zipIdx encA).comp hList
  have hFiltered := filterWith hTest hIndex hZip
  have h := (map (fst encA encUnary)).comp hFiltered
  apply h.of_enc_eq
  intro x
  exact congrArg (encList encA) (indexed_erase_program_zero x.1 x.2).symm
end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawIndexedWirePair := ℕ × (ℕ × ℕ)
def encRawIndexedWirePair : RawIndexedWirePair ↪ Word := encPair encNat (encPair encNat encNat)
abbrev RawCommonNumeratorState := List (ℕ × ℕ) × (List FullRawGate × List ℕ)
def encRawCommonNumeratorState : RawCommonNumeratorState ↪ Word :=
  encPair (encList (encPair encNat encNat)) (encPair (encList encFullRawGate) (encList encNat))
abbrev RawCommonNumeratorInput := List (ℕ × ℕ) × (List RawIndexedWirePair × List FullRawGate)
def encRawCommonNumeratorInput : RawCommonNumeratorInput ↪ Word :=
  encPair (encList (encPair encNat encNat)) (encPair (encList encRawIndexedWirePair) (encList encFullRawGate))
def rawCommonNumeratorStep (s : RawCommonNumeratorState) (p : RawIndexedWirePair) :
    RawCommonNumeratorState :=
  let factors := (s.1.eraseIdx p.1).map Prod.snd
  let next := rawCompileWireProduct factors s.2.1 p.2.1
  (s.1,(next.1,s.2.2++[next.2]))
lemma native_raw_common_numerator_step :
    ComputableTidilyInPolyTime
      (fun q : RawCommonNumeratorState × RawIndexedWirePair => rawCommonNumeratorStep q.1 q.2)
      (encPair encRawCommonNumeratorState encRawIndexedWirePair) encRawCommonNumeratorState := by
  have hs := fst encRawCommonNumeratorState encRawIndexedWirePair
  have hp := snd encRawCommonNumeratorState encRawIndexedWirePair
  have hAll := hs.fst'
  have hGs := hs.snd'.fst'
  have hOut := hs.snd'.snd'
  have hErase := (native_list_eraseIdx_binary (encPair encNat encNat)).comp (hAll.prod hp.fst')
  have hFactors := (map (snd encNat encNat)).comp hErase
  have hNext := native_raw_compile_wire_product.comp (hFactors.prod (hGs.prod hp.snd'.fst'))
  exact hAll.prod (hNext.fst'.prod (listAppend' hOut (cons' hNext.snd' (const []))))
lemma raw_common_numerator_fold (all : List (ℕ × ℕ)) (input : List RawIndexedWirePair)
    (gs : List FullRawGate) (outputs : List ℕ) :
    input.foldl rawCommonNumeratorStep (all,(gs,outputs))=
      (all,((rawCompileCommonNumerators all input gs).1,
        outputs++(rawCompileCommonNumerators all input gs).2)) := by
  induction input generalizing gs outputs with
  | nil => simp [rawCompileCommonNumerators]
  | cons p input ih =>
    simp only [List.foldl_cons,rawCommonNumeratorStep]
    rw [ih]
    simp only [rawCompileCommonNumerators,List.append_assoc,List.singleton_append]
lemma raw_common_numerator_input_payload (x : RawCommonNumeratorInput) :
    (encList (encPair encNat encNat) x.1).length ≤ (encRawCommonNumeratorInput x).length ∧
      (encList encRawIndexedWirePair x.2.1).length ≤ (encRawCommonNumeratorInput x).length ∧
      (encList encFullRawGate x.2.2).length ≤ (encRawCommonNumeratorInput x).length := by
  simp only [encRawCommonNumeratorInput,encPair_apply,List.length_append,length_frame]
  constructor
  · omega
  · constructor <;> omega
lemma raw_indexed_wire_numerator_bits (p : RawIndexedWirePair) :
    p.2.1.bits.length ≤ (encRawIndexedWirePair p).length := by
  simp only [encRawIndexedWirePair,encPair_apply,List.length_append,length_frame,encNat_apply]
  omega
lemma raw_wire_denominator_bits (p : ℕ × ℕ) :
    p.2.bits.length ≤ (encPair encNat encNat p).length := by
  simp only [encPair_apply,List.length_append,length_frame,encNat_apply]
  omega
lemma raw_common_numerator_state_encoded_length (s : RawCommonNumeratorState) :
    (encRawCommonNumeratorState s).length=
      2*(encList (encPair encNat encNat) s.1).length+1+
        (2*(encList encFullRawGate s.2.1).length+1+(encList encNat s.2.2).length) := by
  simp only [encRawCommonNumeratorState,encPair_apply,List.length_append,length_frame]
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_common_numerator_step_bounds (s : RawCommonNumeratorState) (p : RawIndexedWirePair)
    (N : ℕ) (hDens : ∀ w∈s.1,w.2.bits.length ≤ N) (hNum : p.2.1.bits.length ≤ N)
    (hCount : s.2.1.length+s.1.length ≤ (N+1)^2) :
    (rawCommonNumeratorStep s p).2.1.length ≤ s.2.1.length+s.1.length ∧
      (encList encFullRawGate (rawCommonNumeratorStep s p).2.1).length ≤
        (encList encFullRawGate s.2.1).length+64*s.1.length*(N+1)^2 ∧
      (encList encNat (rawCommonNumeratorStep s p).2.2).length ≤
        (encList encNat s.2.2).length+16*(N+1)^2 := by
  let K := (N+1)^2
  let factors := (s.1.eraseIdx p.1).map Prod.snd
  have hK : 1 ≤ K := by dsimp only [K];nlinarith
  have hNK : N ≤ K := by dsimp only [K];nlinarith
  have hFactorsLength : factors.length ≤ s.1.length := by
    simpa only [factors,List.length_map] using List.length_eraseIdx_le s.1 p.1
  have hFactorsBits : ∀ b∈factors,b.bits.length ≤ K := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact (hDens w (List.mem_of_mem_eraseIdx hw)).trans hNK
  have hCap : s.2.1.length+factors.length ≤ K := by dsimp only [K];omega
  obtain ⟨hGrowth,hOutBits⟩ := raw_wire_product_encoding_growth factors s.2.1 p.2.1 K
    hCap (hNum.trans hNK) hFactorsBits
  have hScale : 32*factors.length*(K+1) ≤ 64*s.1.length*K := by
    calc
      _ ≤ 32*s.1.length*(K+1) :=
        Nat.mul_le_mul_right (K+1) (Nat.mul_le_mul_left 32 hFactorsLength)
      _ ≤ 32*s.1.length*(2*K) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hCountOut := raw_wire_product_count factors s.2.1 p.2.1
  have hFrame : (frame (encNat (rawCompileWireProduct factors s.2.1 p.2.1).2)).length ≤ 16*K := by
    simp only [length_frame,encNat_apply]
    omega
  refine ⟨?_,?_,?_⟩
  · change (rawCompileWireProduct factors s.2.1 p.2.1).1.length ≤ _
    rw [hCountOut]
    omega
  · exact hGrowth.trans (Nat.add_le_add_left hScale _)
  · change (encList encNat (s.2.2++[(rawCompileWireProduct factors s.2.1 p.2.1).2])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil]
    omega
end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawCommonNumeratorFoldInvariant (input : RawCommonNumeratorInput)
    (consumed : List RawIndexedWirePair) (s : RawCommonNumeratorState) : Prop :=
  s.1=input.1 ∧
    s.2.1.length ≤ input.2.2.length+consumed.length*input.1.length ∧
    (encList encFullRawGate s.2.1).length ≤ (encList encFullRawGate input.2.2).length+
      64*consumed.length*input.1.length*((encRawCommonNumeratorInput input).length+1)^2 ∧
    (encList encNat s.2.2).length ≤
      16*consumed.length*((encRawCommonNumeratorInput input).length+1)^2
lemma raw_common_numerator_fold_initial (input : RawCommonNumeratorInput) :
    rawCommonNumeratorFoldInvariant input [] (input.1,(input.2.2,[])) := by
  simp [rawCommonNumeratorFoldInvariant,encList_nil]
lemma raw_common_numerator_fold_preserve (input : RawCommonNumeratorInput)
    (consumed : List RawIndexedWirePair) (s : RawCommonNumeratorState) (p : RawIndexedWirePair)
    (hPrefix : consumed++[p] <+: input.2.1)
    (hI : rawCommonNumeratorFoldInvariant input consumed s) :
    rawCommonNumeratorFoldInvariant input (consumed++[p]) (rawCommonNumeratorStep s p) := by
  rcases hI with ⟨hAll,hCount,hGs,hOut⟩
  let N := (encRawCommonNumeratorInput input).length
  have hp := raw_common_numerator_input_payload input
  have hInputLength := (length_le_length_encList encRawIndexedWirePair input.2.1).trans hp.2.1
  have hAllLength := (length_le_length_encList (encPair encNat encNat) input.1).trans hp.1
  have hGsLength := (length_le_length_encList encFullRawGate input.2.2).trans hp.2.2
  have hConsumed := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hConsumed
  have ht : consumed.length+1 ≤ N := hConsumed.trans hInputLength
  have hMul : (consumed.length+1)*input.1.length ≤ N*N :=
    Nat.mul_le_mul ht hAllLength
  have hCap : s.2.1.length+s.1.length ≤ (N+1)^2 := by
    rw [hAll]
    nlinarith
  have hDens : ∀ w∈s.1,w.2.bits.length ≤ N := by
    intro w hw
    have hw' : w∈input.1 := by simpa only [hAll] using hw
    exact (raw_wire_denominator_bits w).trans
      ((member_encoded_length_le (encPair encNat encNat) input.1 w hw').trans hp.1)
  have hMem : p∈input.2.1 := hPrefix.subset (by simp)
  have hNum : p.2.1.bits.length ≤ N :=
    (raw_indexed_wire_numerator_bits p).trans
      ((member_encoded_length_le encRawIndexedWirePair input.2.1 p hMem).trans hp.2.1)
  obtain ⟨hNewCount,hGrowGs,hGrowOut⟩ :=
    raw_common_numerator_step_bounds s p N hDens hNum hCap
  refine ⟨hAll,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul]
    have hAllLengthEq := congrArg List.length hAll
    omega
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.2.1).length+64*s.1.length*(N+1)^2 := hGrowGs
      _ = (encList encFullRawGate s.2.1).length+64*input.1.length*(N+1)^2 := by rw [hAll]
      _ ≤ (encList encFullRawGate input.2.2).length+
          64*consumed.length*input.1.length*(N+1)^2+64*input.1.length*(N+1)^2 :=
        Nat.add_le_add_right hGs _
      _ = (encList encFullRawGate input.2.2).length+
          64*(consumed.length+1)*input.1.length*(N+1)^2 := by ring
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encNat s.2.2).length+16*(N+1)^2 := hGrowOut
      _ ≤ 16*consumed.length*(N+1)^2+16*(N+1)^2 := Nat.add_le_add_right hOut _
      _ = 16*(consumed.length+1)*(N+1)^2 := by ring
lemma raw_common_numerator_fold_encoded_bound (input : RawCommonNumeratorInput)
    (consumed : List RawIndexedWirePair) (s : RawCommonNumeratorState)
    (hPrefix : consumed <+: input.2.1) (hI : rawCommonNumeratorFoldInvariant input consumed s) :
    (encRawCommonNumeratorState s).length ≤ 4096*((encRawCommonNumeratorInput input).length+1)^4 := by
  rcases hI with ⟨hAll,hCount,hGs,hOut⟩
  let N := (encRawCommonNumeratorInput input).length
  let K := (N+1)^2
  have hp := raw_common_numerator_input_payload input
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans ((length_le_length_encList encRawIndexedWirePair input.2.1).trans hp.2.1)
  have hm : input.1.length ≤ N :=
    (length_le_length_encList (encPair encNat encNat) input.1).trans hp.1
  have hK : 1 ≤ K := by dsimp only [K];nlinarith
  have hNK : N ≤ K := by dsimp only [K];nlinarith
  have hNNK : N*N ≤ K := by dsimp only [K];nlinarith
  have hKK : K ≤ K*K := by nlinarith
  have hMul : consumed.length*input.1.length ≤ K := (Nat.mul_le_mul hc hm).trans hNNK
  have hGsScale : 64*consumed.length*input.1.length*K ≤ 64*K*K := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right K (Nat.mul_le_mul_left 64 hMul)
  have hOutScale : 16*consumed.length*K ≤ 16*K*K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left 16 (hc.trans hNK))
  have hGsBound : (encList encFullRawGate s.2.1).length ≤ N+64*K*K :=
    hGs.trans (Nat.add_le_add hp.2.2 hGsScale)
  have hOutBound := hOut.trans hOutScale
  have hAllBound : (encList (encPair encNat encNat) s.1).length ≤ N := by
    rw [hAll]
    exact hp.1
  rw [raw_common_numerator_state_encoded_length]
  have hPow : (N+1)^4=K*K := by dsimp only [K];ring
  change _ ≤ 4096*(N+1)^4
  rw [hPow]
  nlinarith
end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_common_numerators :
    ComputableTidilyInPolyTime
      (fun input : RawCommonNumeratorInput =>
        rawCompileCommonNumerators input.1 input.2.1 input.2.2)
      encRawCommonNumeratorInput (encPair (encList encFullRawGate) (encList encNat)) := by
  have hi := id' (encIn := encRawCommonNumeratorInput)
  have hList := hi.snd'.fst'
  have hInit := hi.fst'.prod (hi.snd'.snd'.prod (const (encMid := encList encNat) ([] : List ℕ)))
  have h := foldl_spec (list := fun input : RawCommonNumeratorInput => input.2.1)
    (init := fun input : RawCommonNumeratorInput => (input.1,(input.2.2,[])))
    (step := rawCommonNumeratorStep) hList hInit native_raw_common_numerator_step
    rawCommonNumeratorFoldInvariant raw_common_numerator_fold_initial raw_common_numerator_fold_preserve
    (PolyBounded.of_forall_le 4096 4 (fun _ => le_rfl)) raw_common_numerator_fold_encoded_bound
  have hout := h.1.snd'
  apply hout.of_enc_eq
  intro input
  rw [raw_common_numerator_fold]
  simp only [List.nil_append]
end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_common_denominator_circuit :
    ComputableTidilyInPolyTime rawCommonDenominatorCircuit encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn := encFullRawCircuit)
  have hData := native_raw_compile_fraction_gates.comp hi.snd'.fst'
  have hLookup : ComputableTidilyInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ => q.1[q.2]?.getD (0,0))
      (encPair (encList (encPair encNat encNat)) encNat) (encPair encNat encNat) := by
    have h := listGetD_binary (encA := encPair encNat encNat) ((0,0) : ℕ × ℕ)
      (fst (encList (encPair encNat encNat)) encNat) (snd (encList (encPair encNat encNat)) encNat)
    apply h.of_enc_eq
    intro q
    simp only [List.getD_eq_getElem?_getD]
  have hSelected := mapWith hLookup hData.snd' hi.snd'.snd'
  have hDens := (map (snd encNat encNat)).comp hSelected
  have hCommon := native_raw_compile_wire_product.comp
    (hDens.prod (hData.fst'.prod (const (encMid := encNat) 0)))
  have hIndexMap := (unary_to_binary.comp (snd (encPair encNat encNat) encUnary)).prod
    (fst (encPair encNat encNat) encUnary)
  have hIndexed := (map hIndexMap).comp ((zipIdx (encPair encNat encNat)).comp hSelected)
  have hNums := native_raw_compile_common_numerators.comp
    (hSelected.prod (hIndexed.prod hCommon.fst'))
  have h := hi.fst'.prod (hNums.fst'.prod (cons' hCommon.snd' hNums.snd'))
  apply h.of_enc_eq
  intro C
  rfl
end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawScaleState := ℕ × (List FullRawGate × List ℕ)
def encRawScaleState : RawScaleState ↪ Word :=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
abbrev RawScaleInput := ℕ × (List ℕ × List FullRawGate)
def encRawScaleInput : RawScaleInput ↪ Word :=
  encPair encNat (encPair (encList encNat) (encList encFullRawGate))
def rawScaleStep (s : RawScaleState) (o : ℕ) : RawScaleState :=
  (s.1,(s.2.1++[fullRawOperation 4 (s.1,o)],s.2.2++[s.2.1.length]))
lemma native_raw_scale_step :
    ComputableTidilyInPolyTime (fun q : RawScaleState × ℕ => rawScaleStep q.1 q.2)
      (encPair encRawScaleState encNat) encRawScaleState := by
  have hs := fst encRawScaleState encNat
  have ho := snd encRawScaleState encNat
  have hU := hs.fst'
  have hGs := hs.snd'.fst'
  have hOutputs := hs.snd'.snd'
  have hGate := native_full_raw_operation.comp ((const 4).prod (hU.prod ho))
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  exact hU.prod ((listAppend' hGs (cons' hGate (const []))).prod
    (listAppend' hOutputs (cons' hK (const []))))
lemma raw_scale_fold (u : ℕ) (input : List ℕ) (gs : List FullRawGate) (outputs : List ℕ) :
    input.foldl rawScaleStep (u,(gs,outputs))=
      (u,((rawCompileScaleOutputs u input gs).1,outputs++(rawCompileScaleOutputs u input gs).2)) := by
  induction input generalizing gs outputs with
  | nil => simp [rawCompileScaleOutputs]
  | cons o input ih =>
    simp only [List.foldl_cons,rawScaleStep]
    rw [ih]
    simp only [rawCompileScaleOutputs,List.append_assoc,List.singleton_append]
lemma raw_scale_input_payload (x : RawScaleInput) :
    x.1.bits.length ≤ (encRawScaleInput x).length ∧
      (encList encNat x.2.1).length ≤ (encRawScaleInput x).length ∧
      (encList encFullRawGate x.2.2).length ≤ (encRawScaleInput x).length := by
  simp only [encRawScaleInput,encPair_apply,List.length_append,length_frame,encNat_apply]
  constructor
  · omega
  · constructor <;> omega
lemma raw_scale_state_encoded_length (s : RawScaleState) :
    (encRawScaleState s).length=2*s.1.bits.length+1+
      (2*(encList encFullRawGate s.2.1).length+1+(encList encNat s.2.2).length) := by
  simp only [encRawScaleState,encPair_apply,List.length_append,length_frame,encNat_apply]
end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawScaleFoldInvariant (input : RawScaleInput) (consumed : List ℕ) (s : RawScaleState) : Prop :=
  s.1=input.1 ∧ s.2.1.length ≤ input.2.2.length+consumed.length ∧
    (encList encFullRawGate s.2.1).length ≤ (encList encFullRawGate input.2.2).length+
      32*consumed.length*((encRawScaleInput input).length+1) ∧
    (encList encNat s.2.2).length ≤ 8*consumed.length*((encRawScaleInput input).length+1)
lemma raw_scale_fold_initial (input : RawScaleInput) :
    rawScaleFoldInvariant input [] (input.1,(input.2.2,[])) := by
  simp [rawScaleFoldInvariant,encList_nil]
lemma raw_scale_fold_preserve (input : RawScaleInput) (consumed : List ℕ)
    (s : RawScaleState) (o : ℕ) (hPrefix : consumed++[o] <+: input.2.1)
    (hI : rawScaleFoldInvariant input consumed s) :
    rawScaleFoldInvariant input (consumed++[o]) (rawScaleStep s o) := by
  rcases hI with ⟨hU,hCount,hGs,hOut⟩
  let N := (encRawScaleInput input).length
  have hp := raw_scale_input_payload input
  have hInputCount := (length_le_length_encList encNat input.2.1).trans hp.2.1
  have hGsCount := (length_le_length_encList encFullRawGate input.2.2).trans hp.2.2
  have hConsumed := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hConsumed
  have hc : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.2.1.length ≤ 2*N := by dsimp only [N];omega
  have hUBits : s.1.bits.length ≤ N := by rw [hU];exact hp.1
  have hMem : o∈input.2.1 := hPrefix.subset (by simp)
  have hoBits := (member_encoded_length_le encNat input.2.1 o hMem).trans hp.2.1
  simp only [encNat_apply] at hoBits
  have hGateFrame := full_raw_operation_frame_bits_bound 4 s.1 o N (by decide) hUBits hoBits
  have hWireBits := (raw_sparse_bits_length_le_self s.2.1.length).trans hCountN
  have hOutputFrame : (frame (encNat s.2.1.length)).length ≤ 8*(N+1) := by
    simp only [length_frame,encNat_apply]
    omega
  refine ⟨hU,?_,?_,?_⟩
  · change (s.2.1++[fullRawOperation 4 (s.1,o)]).length ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  · change (encList encFullRawGate (s.2.1++[fullRawOperation 4 (s.1,o)])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil,
      List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.2.1).length+32*(N+1) := by omega
      _ ≤ (encList encFullRawGate input.2.2).length+
          32*consumed.length*(N+1)+32*(N+1) := Nat.add_le_add_right hGs _
      _ = (encList encFullRawGate input.2.2).length+
          32*(consumed.length+1)*(N+1) := by ring
  · change (encList encNat (s.2.2++[s.2.1.length])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil,
      List.length_singleton]
    calc
      _ ≤ (encList encNat s.2.2).length+8*(N+1) := by omega
      _ ≤ 8*consumed.length*(N+1)+8*(N+1) := Nat.add_le_add_right hOut _
      _ = 8*(consumed.length+1)*(N+1) := by ring
lemma raw_scale_fold_encoded_bound (input : RawScaleInput) (consumed : List ℕ)
    (s : RawScaleState) (hPrefix : consumed <+: input.2.1)
    (hI : rawScaleFoldInvariant input consumed s) :
    (encRawScaleState s).length ≤ 1024*((encRawScaleInput input).length+1)^2 := by
  rcases hI with ⟨hU,hCount,hGs,hOut⟩
  let N := (encRawScaleInput input).length
  have hp := raw_scale_input_payload input
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans ((length_le_length_encList encNat input.2.1).trans hp.2.1)
  have hGsScale : 32*consumed.length*(N+1) ≤ 32*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 32 hc)
  have hOutScale : 8*consumed.length*(N+1) ≤ 8*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 8 hc)
  have hGsBound := hGs.trans (Nat.add_le_add hp.2.2 hGsScale)
  have hOutBound := hOut.trans hOutScale
  have hUBits : s.1.bits.length ≤ N := by rw [hU];exact hp.1
  rw [raw_scale_state_encoded_length]
  change _ ≤ 1024*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_scale_outputs :
    ComputableTidilyInPolyTime
      (fun input : RawScaleInput => rawCompileScaleOutputs input.1 input.2.1 input.2.2)
      encRawScaleInput (encPair (encList encFullRawGate) (encList encNat)) := by
  have hi := id' (encIn := encRawScaleInput)
  have hInit := hi.fst'.prod (hi.snd'.snd'.prod (const (encMid := encList encNat) ([] : List ℕ)))
  have h := foldl_spec (list := fun input : RawScaleInput => input.2.1)
    (init := fun input : RawScaleInput => (input.1,(input.2.2,[]))) (step := rawScaleStep)
    hi.snd'.fst' hInit native_raw_scale_step rawScaleFoldInvariant
    raw_scale_fold_initial raw_scale_fold_preserve
    (PolyBounded.of_forall_le 1024 2 (fun _ => le_rfl)) raw_scale_fold_encoded_bound
  have hout := h.1.snd'
  apply hout.of_enc_eq
  intro input
  rw [raw_scale_fold]
  simp only [List.nil_append]
end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_shift_gate_variable :
    ComputableTidilyInPolyTime rawShiftGateVariable encFullRawGate encFullRawGate := by
  have hi := id' (encIn := encFullRawGate)
  exact ite_decide (decide_eq' hi.fst' (const 0))
    (native_full_raw_variable.comp (binary_add' hi.snd'.fst' (const 1))) hi
lemma native_raw_with_denominator_variable :
    ComputableTidilyInPolyTime rawWithDenominatorVariable encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn := encFullRawCircuit)
  have hGs := (map native_raw_shift_gate_variable).comp hi.snd'.fst'
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  have hHead := (headD (encA := encNat) (encL := encList encNat) (0 : ℕ)).comp hi.snd'.snd'
  have hTail := (tail (encA := encNat) (encL := encList encNat)).comp hi.snd'.snd'
  have hVar := const (encIn := encFullRawCircuit) (encMid := encFullRawGate) (fullRawVariable 0)
  have hOne := const (encIn := encFullRawCircuit) (encMid := encFullRawGate) (fullRawConstant rawUnitScalar)
  have hMul := native_full_raw_operation.comp ((const 4).prod (hK.prod hHead))
  have hSub := native_full_raw_operation.comp ((const 3).prod
    ((binary_add' hK (const 2)).prod (binary_add' hK (const 1))))
  have hInitial := listAppend' hGs (cons' hVar (cons' hOne (cons' hMul (cons' hSub (const [])))))
  have hScaled := native_raw_compile_scale_outputs.comp (hK.prod (hTail.prod hInitial))
  have h := (binary_add' hi.fst' (const 1)).prod
    (hScaled.fst'.prod (cons' (binary_add' hK (const 3)) hScaled.snd'))
  apply h.of_enc_eq
  intro B
  rfl
lemma native_raw_division_removed_circuit :
    ComputableTidilyInPolyTime rawDivisionRemovedCircuit encFullRawCircuit encFullRawCircuit :=
  native_raw_with_denominator_variable.comp native_raw_common_denominator_circuit
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
namespace APSCounting893.Main
lemma uniform_division_removal_circuit_encoding_proof :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        f ([false] ++ P.encode ++ C.encode)=
          [false] ++ P.encode ++ (divisionRemovedCircuit C).encode := by
  refine ⟨divisionRemovalWordConverter,
    native_division_removal_word_converter native_raw_division_removed_circuit,?_⟩
  intro P n C
  exact division_removal_word_converter_code P C
end APSCounting893.Main
end Component_57

open APSCounting893.Main
theorem solution :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        f ([false] ++ P.encode ++ C.encode)=
          [false] ++ P.encode ++ (divisionRemovedCircuit C).encode := by
  exact uniform_division_removal_circuit_encoding_proof
