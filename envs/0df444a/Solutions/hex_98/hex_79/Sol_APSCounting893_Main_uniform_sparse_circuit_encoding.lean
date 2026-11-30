-- Prove2me | solution 1 for APSCounting893.Main.uniform_sparse_circuit_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:09:59.709164+00:00
-- url     : https://prove2.me/submissions/8944bbd9-854f-45ee-9afc-2e0056bb0dcf

import Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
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
end Component_23

section Component_24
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
end Component_24

section Component_25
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
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def rawBinaryPowerCode : List Bool → List FullRawGate → ℕ → ℕ →
    List FullRawGate × (ℕ × ℕ)
  | [],gs,a,b => (gs,(a,b))
  | bit::rest,gs,a,b =>
      let next := if bit then gs++[fullRawOperation 4 (a,b)] else gs
      let a' := if bit then gs.length else a
      rawBinaryPowerCode rest (next++[fullRawOperation 4 (b,b)]) a' next.length
lemma raw_sparse_bit_program (bits : List Bool) (gs : List FullRawGate)
    (s a b : ℕ) (outputs : List ℕ) :
    (bits.map rawSparseExponentBit).foldl rawSparseInstructionStep
      (gs,(s,(a,(b,outputs)))) =
      let p := rawBinaryPowerCode bits gs a b
      (p.1,(s,(p.2.1,(p.2.2,outputs)))) := by
  induction bits generalizing gs a b with
  | nil => rfl
  | cons bit rest ih =>
    cases bit <;>
      simp [List.foldl_cons,rawSparseExponentBit,rawSparseInstructionStep,rawBinaryPowerCode,ih]
lemma raw_binary_power_code_typed {n : ℕ} (bits : List Bool) (gs : List (ArithmeticGate n))
    (a b : ℕ) :
    ∃ b' : ℕ, rawBinaryPowerCode bits (gs.map ArithmeticGate.fullRaw) a b =
      ((compileBinaryPowers bits gs a b).1.map ArithmeticGate.fullRaw,
        ((compileBinaryPowers bits gs a b).2,b')) := by
  induction bits generalizing gs a b with
  | nil => exact ⟨b,rfl⟩
  | cons bit rest ih =>
    cases bit with
    | false =>
      have h := ih (gs++[ArithmeticGate.mul b b]) a gs.length
      rw [List.map_append,List.map_singleton] at h
      simp only [ArithmeticGate.fullRaw] at h
      simpa only [rawBinaryPowerCode,compileBinaryPowers,Bool.false_eq_true,if_false,
        List.length_map] using h
    | true =>
      have h := ih ((gs++[ArithmeticGate.mul a b])++[ArithmeticGate.mul b b])
        gs.length (gs++[ArithmeticGate.mul a b]).length
      rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton] at h
      simp only [ArithmeticGate.fullRaw] at h
      simpa only [rawBinaryPowerCode,compileBinaryPowers,if_true,List.length_map,
        List.length_append,List.length_singleton] using h
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def rawVariablePowerCode : List (ℕ × ℕ) → List FullRawGate → ℕ → ℕ →
    List FullRawGate × (ℕ × ℕ)
  | [],gs,a,b => (gs,(a,b))
  | v::rest,gs,a,_ =>
      let p := rawBinaryPowerCode v.1.bits (gs++[fullRawVariable v.2]) a gs.length
      rawVariablePowerCode rest p.1 p.2.1 p.2.2
lemma raw_sparse_variable_program (vars : List (ℕ × ℕ)) (gs : List FullRawGate)
    (s a b : ℕ) (outputs : List ℕ) :
    (vars.flatMap rawSparseVariableInstructions).foldl rawSparseInstructionStep
      (gs,(s,(a,(b,outputs)))) =
      let p := rawVariablePowerCode vars gs a b
      (p.1,(s,(p.2.1,(p.2.2,outputs)))) := by
  induction vars generalizing gs a b with
  | nil => rfl
  | cons v rest ih =>
    simp [List.flatMap_cons,List.foldl_append,rawSparseVariableInstructions,
      rawSparseBeginVariable,rawSparseInstructionStep,rawVariablePowerCode,
      raw_sparse_bit_program,ih]
lemma raw_variable_power_code_typed {n : ℕ} (exponent : Fin n → ℕ) (vars : List (Fin n))
    (gs : List (ArithmeticGate n)) (a b : ℕ) :
    ∃ b' : ℕ, rawVariablePowerCode (vars.map (fun i => (exponent i,i.val)))
      (gs.map ArithmeticGate.fullRaw) a b =
      ((compileVariablePowers exponent vars gs a).1.map ArithmeticGate.fullRaw,
        ((compileVariablePowers exponent vars gs a).2,b')) := by
  induction vars generalizing gs a b with
  | nil => exact ⟨b,rfl⟩
  | cons i rest ih =>
    let next := compileBinaryPowers (exponent i).bits (gs++[ArithmeticGate.variable i]) a gs.length
    obtain ⟨b1,hFirst⟩ := raw_binary_power_code_typed (exponent i).bits
      (gs++[ArithmeticGate.variable i]) a gs.length
    rw [List.map_append,List.map_singleton] at hFirst
    simp only [ArithmeticGate.fullRaw] at hFirst
    simp only [List.map_cons,rawVariablePowerCode,List.length_map]
    rw [hFirst]
    exact ih next.1 next.2 b1
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
lemma raw_sparse_begin_output_step (gs : List FullRawGate) (s a b : ℕ) (out : List ℕ) :
    rawSparseInstructionStep (gs,(s,(a,(b,out)))) rawSparseBeginOutput=
      (gs++[fullRawConstant []],(gs.length,(a,(b,out)))) := rfl
lemma raw_sparse_begin_term_step (gs : List FullRawGate) (s a b : ℕ) (out : List ℕ)
    (cs : List RawRational) :
    rawSparseInstructionStep (gs,(s,(a,(b,out)))) (rawSparseBeginTerm cs)=
      (gs++[fullRawConstant cs],(s,(gs.length,(b,out)))) := rfl
lemma raw_sparse_finish_term_step (gs : List FullRawGate) (s a b : ℕ) (out : List ℕ) :
    rawSparseInstructionStep (gs,(s,(a,(b,out)))) rawSparseFinishTerm=
      (gs++[fullRawOperation 2 (s,a)],(gs.length,(a,(b,out)))) := rfl
lemma raw_sparse_finish_output_step (gs : List FullRawGate) (s a b : ℕ) (out : List ℕ) :
    rawSparseInstructionStep (gs,(s,(a,(b,out)))) rawSparseFinishOutput=
      (gs,(s,(a,(b,out++[s])))) := rfl
end APSCounting893.Main
end Component_28

section Component_29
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
end Component_29

section Component_30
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
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
lemma sparse_exponent_zip_idx {n : ℕ} (exponent : Fin n → ℕ) :
    (List.ofFn exponent).zipIdx=
      (List.ofFn (id : Fin n → Fin n)).map (fun i => (exponent i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hIn : i < n := by simpa using hi
    simp [hIn]
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_sparse_term_program_typed {n : ℕ} (term : SparseTerm n)
    (gs : List (ArithmeticGate n)) (s a b : ℕ) (outputs : List ℕ) :
    ∃ b' : ℕ,
      (rawSparseTermInstructions (rawSparseTermOfTyped term)).foldl rawSparseInstructionStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,outputs)))) =
      let next := compileSparseTerm term gs
      ((next.1++[ArithmeticGate.add s next.2]).map ArithmeticGate.fullRaw,
        (next.1.length,(next.2,(b',outputs)))) := by
  let gsC := gs++[ArithmeticGate.constant term.coefficient]
  obtain ⟨b1,hVar⟩ := raw_variable_power_code_typed term.exponent (List.ofFn id)
    gsC gs.length b
  simp only [gsC,List.map_append,List.map_singleton,ArithmeticGate.fullRaw] at hVar
  refine ⟨b1,?_⟩
  simp only [rawSparseTermInstructions,rawSparseTermOfTyped,List.foldl_cons,
    List.foldl_append,List.foldl_nil]
  rw [raw_sparse_begin_term_step]
  simp only [List.length_map]
  rw [raw_sparse_variable_program,sparse_exponent_zip_idx,hVar]
  rw [raw_sparse_finish_term_step]
  simp only [List.length_map,List.map_append,List.map_singleton,ArithmeticGate.fullRaw,
    compileSparseTerm,gsC]
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_sparse_terms_program_typed {n : ℕ} (terms : List (SparseTerm n))
    (gs : List (ArithmeticGate n)) (s a b : ℕ) (outputs : List ℕ) :
    ∃ a' b' : ℕ,
      ((terms.map rawSparseTermOfTyped).flatMap rawSparseTermInstructions).foldl rawSparseInstructionStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,outputs)))) =
      let next := compileSparseTerms terms gs s
      (next.1.map ArithmeticGate.fullRaw,(next.2,(a',(b',outputs)))) := by
  induction terms generalizing gs s a b outputs with
  | nil => exact ⟨a,b,rfl⟩
  | cons term rest ih =>
    obtain ⟨b1,hHead⟩ := raw_sparse_term_program_typed term gs s a b outputs
    simp only [List.map_cons,List.flatMap_cons,List.foldl_append]
    rw [hHead]
    let next := compileSparseTerm term gs
    exact ih (next.1++[ArithmeticGate.add s next.2]) next.1.length next.2 b1 outputs
lemma raw_sparse_output_program_typed {n : ℕ} (terms : List (SparseTerm n))
    (gs : List (ArithmeticGate n)) (s a b : ℕ) (outputs : List ℕ) :
    ∃ a' b' : ℕ,
      (rawSparseOutputInstructions (terms.map rawSparseTermOfTyped)).foldl rawSparseInstructionStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,outputs)))) =
      let next := compileSparseOutput terms gs
      (next.1.map ArithmeticGate.fullRaw,(next.2,(a',(b',outputs++[next.2])))) := by
  obtain ⟨a1,b1,hTerms⟩ := raw_sparse_terms_program_typed terms
    (gs++[ArithmeticGate.constant []]) gs.length a b outputs
  simp only [List.map_append,List.map_singleton,ArithmeticGate.fullRaw,List.map_nil] at hTerms
  refine ⟨a1,b1,?_⟩
  simp only [rawSparseOutputInstructions,List.foldl_cons,List.foldl_append,List.foldl_nil]
  rw [raw_sparse_begin_output_step]
  simp only [List.length_map]
  rw [hTerms,raw_sparse_finish_output_step]
  rfl
end APSCounting893.Main
end Component_33

section Component_34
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
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawSparseTaggedParts (x : Word) : Word × (ℕ × RawSparseSystem) :=
  let w := x.drop 1
  (coefficientPresentationPrefix w,
    ((decodeRawSparseSystem (coefficientPresentationRest w)).getD ((0,[]),[])).1)
lemma native_raw_sparse_tagged_parts :
    ComputableTidilyInPolyTime rawSparseTaggedParts encBits
      (encPair encBits (encPair encNat encRawSparseSystem)) := by
  have hWord := bitsDropWithInput (id' (encIn:=encBits)) (const (1 : ℕ))
  have hPrefix := native_coefficient_presentation_prefix.comp hWord
  have hRest := native_coefficient_presentation_rest.comp hWord
  have hData := (optionGetDWithInput (native_decode_raw_sparse_system.comp hRest)
    (const (((0,[]),[]) : (ℕ × RawSparseSystem) × Word))).fst'
  exact hPrefix.prod hData
lemma raw_sparse_tagged_parts_code (P : CoefficientPresentation) {n : ℕ} (S : SparseSystem n) :
    rawSparseTaggedParts ([true]++P.encode++encodeSparse S)=
      (P.encode,(n,rawSparseSystemOfTyped S)) := by
  simp only [rawSparseTaggedParts,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  rw [coefficient_presentation_prefix_code,coefficient_presentation_rest_code]
  have hDecode : decodeRawSparseSystem (encodeSparse S)=some ((n,rawSparseSystemOfTyped S),[]) := by
    simpa only [List.append_nil] using decode_raw_sparse_system_code S []
  rw [hDecode]
  rfl
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_sparse_begin_term :
    ComputableTidilyInPolyTime rawSparseBeginTerm (encList encFullRawRational) encRawSparseInstruction :=
  (const 1).prod ((const 0).prod ((id' (encIn:=encList encFullRawRational)).prod (const false)))
lemma native_raw_sparse_begin_variable :
    ComputableTidilyInPolyTime rawSparseBeginVariable encNat encRawSparseInstruction :=
  (const 2).prod ((id' (encIn:=encNat)).prod ((const ([] : List RawRational)).prod (const false)))
lemma native_raw_sparse_exponent_bit :
    ComputableTidilyInPolyTime rawSparseExponentBit encBool encRawSparseInstruction :=
  (const 3).prod ((const 0).prod ((const ([] : List RawRational)).prod (id' (encIn:=encBool))))
lemma native_raw_sparse_variable_instructions :
    ComputableTidilyInPolyTime rawSparseVariableInstructions
      (encPair encNat encUnary) (encList encRawSparseInstruction) := by
  have hi := unary_to_binary.comp (snd encNat encUnary)
  have hBits := bitsToList.comp (natBits.comp (fst encNat encUnary))
  have hMapped := (map native_raw_sparse_exponent_bit).comp hBits
  exact cons' (native_raw_sparse_begin_variable.comp hi) hMapped
lemma native_raw_sparse_term_instructions :
    ComputableTidilyInPolyTime rawSparseTermInstructions encRawSparseTerm
      (encList encRawSparseInstruction) := by
  have hi := id' (encIn:=encRawSparseTerm)
  have hVars := (zipIdx encNat).comp hi.snd'
  have hBlocks := (map native_raw_sparse_variable_instructions).comp hVars
  have hFlat := (flatten encRawSparseInstruction).comp hBlocks
  have h := cons' (native_raw_sparse_begin_term.comp hi.fst')
    (listAppend' hFlat (const [rawSparseFinishTerm]))
  apply h.of_enc_eq
  intro t
  simp only [rawSparseTermInstructions,Function.comp_apply,List.flatMap_def]
lemma native_raw_sparse_output_instructions :
    ComputableTidilyInPolyTime rawSparseOutputInstructions (encList encRawSparseTerm)
      (encList encRawSparseInstruction) := by
  have hBlocks := map native_raw_sparse_term_instructions
  have hFlat := (flatten encRawSparseInstruction).comp hBlocks
  have h := cons' (const rawSparseBeginOutput) (listAppend' hFlat (const [rawSparseFinishOutput]))
  apply h.of_enc_eq
  intro terms
  simp only [rawSparseOutputInstructions,Function.comp_apply,List.flatMap_def]
lemma native_raw_sparse_system_instructions :
    ComputableTidilyInPolyTime rawSparseSystemInstructions encRawSparseSystem
      (encList encRawSparseInstruction) := by
  have h := (flatten encRawSparseInstruction).comp (map native_raw_sparse_output_instructions)
  apply h.of_enc_eq
  intro S
  simp only [rawSparseSystemInstructions,Function.comp_apply,List.flatMap_def]
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma raw_sparse_instruction_gate_count (s : RawSparseBuildState) (i : RawSparseInstruction) :
    (rawSparseInstructionStep s i).1.length ≤ s.1.length+2 := by
  unfold rawSparseInstructionStep
  split_ifs <;> simp_all only [List.length_append,List.length_singleton] <;> omega
lemma raw_sparse_instruction_gate_mono (s : RawSparseBuildState) (i : RawSparseInstruction) :
    s.1.length ≤ (rawSparseInstructionStep s i).1.length := by
  unfold rawSparseInstructionStep
  split_ifs <;> simp_all only [List.length_append,List.length_singleton] <;> omega
lemma raw_sparse_instruction_output_count (s : RawSparseBuildState) (i : RawSparseInstruction) :
    (rawSparseInstructionStep s i).2.2.2.2.length ≤ s.2.2.2.2.length+1 := by
  unfold rawSparseInstructionStep
  split_ifs <;> simp_all only [List.length_append,List.length_singleton] <;> omega
def rawSparseWireBound (s : RawSparseBuildState) : Prop :=
  s.2.1 ≤ s.1.length ∧ s.2.2.1 ≤ s.1.length ∧ s.2.2.2.1 ≤ s.1.length
lemma raw_sparse_instruction_wire_bound (s : RawSparseBuildState) (i : RawSparseInstruction)
    (h : rawSparseWireBound s) : rawSparseWireBound (rawSparseInstructionStep s i) := by
  rcases h with ⟨hSum,hTerm,hBase⟩
  unfold rawSparseWireBound rawSparseInstructionStep
  split_ifs <;> simp_all only [List.length_append,List.length_singleton]
  all_goals refine ⟨?_,?_,?_⟩
  all_goals first | trivial | omega
end APSCounting893.Main
end Component_37

section Component_38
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
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_sparse_instruction_gate_growth (s : RawSparseBuildState) (i : RawSparseInstruction)
    (N : ℕ) (hWire : rawSparseWireBound s) (hCount : s.1.length ≤ 2*N)
    (hInstruction : (encRawSparseInstruction i).length ≤ N) :
    (encList encFullRawGate (rawSparseInstructionStep s i).1).length ≤
      (encList encFullRawGate s.1).length+64*(N+1) := by
  rcases hWire with ⟨hSum,hTerm,hBase⟩
  have hPayload := raw_sparse_instruction_payload_bounds i N hInstruction
  have hZero := full_raw_constant_frame_bound [] N (by simp [encList_nil])
  have hConstant := full_raw_constant_frame_bound i.2.2.1 N hPayload.2
  have hVariable := full_raw_variable_frame_bound i.2.1 N hPayload.1
  have hMul := full_raw_operation_frame_bound 4 s.2.2.1 s.2.2.2.1 N (by decide)
    (hTerm.trans hCount) (hBase.trans hCount)
  have hSquare := full_raw_operation_frame_bound 4 s.2.2.2.1 s.2.2.2.1 N (by decide)
    (hBase.trans hCount) (hBase.trans hCount)
  have hAdd := full_raw_operation_frame_bound 2 s.2.1 s.2.2.1 N (by decide)
    (hSum.trans hCount) (hTerm.trans hCount)
  unfold rawSparseInstructionStep
  split_ifs <;> simp_all only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil] <;> omega
lemma raw_sparse_instruction_output_growth (s : RawSparseBuildState) (i : RawSparseInstruction)
    (N : ℕ) (hWire : rawSparseWireBound s) (hCount : s.1.length ≤ 2*N) :
    (encList encNat (rawSparseInstructionStep s i).2.2.2.2).length ≤
      (encList encNat s.2.2.2.2).length+64*(N+1) := by
  have hSumBits := (raw_sparse_bits_length_le_self s.2.1).trans (hWire.1.trans hCount)
  unfold rawSparseInstructionStep
  split_ifs <;> simp_all only [encList_append,encList_cons,encList_nil,List.length_append,
    List.length_nil,length_frame,encNat_apply] <;> omega
lemma raw_sparse_state_encoded_length (s : RawSparseBuildState) :
    (encRawSparseBuildState s).length=
      2*(encList encFullRawGate s.1).length+1+
      (2*s.2.1.bits.length+1+(2*s.2.2.1.bits.length+1+
        (2*s.2.2.2.1.bits.length+1+(encList encNat s.2.2.2.2).length))) := by
  simp only [encRawSparseBuildState,encPair_apply,List.length_append,length_frame,encNat_apply]
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawSparseFoldInvariant (input consumed : List RawSparseInstruction) (s : RawSparseBuildState) : Prop :=
  s.1.length ≤ 2*consumed.length ∧ rawSparseWireBound s ∧
    (encList encFullRawGate s.1).length ≤
      64*consumed.length*((encList encRawSparseInstruction input).length+1) ∧
    (encList encNat s.2.2.2.2).length ≤
      64*consumed.length*((encList encRawSparseInstruction input).length+1)
lemma raw_sparse_fold_initial (input : List RawSparseInstruction) :
    rawSparseFoldInvariant input [] rawSparseInitialState := by
  simp [rawSparseFoldInvariant,rawSparseInitialState,rawSparseWireBound,encList_nil]
lemma raw_sparse_fold_preserve (input consumed : List RawSparseInstruction)
    (s : RawSparseBuildState) (i : RawSparseInstruction)
    (hPrefix : consumed++[i] <+: input) (hI : rawSparseFoldInvariant input consumed s) :
    rawSparseFoldInvariant input (consumed++[i]) (rawSparseInstructionStep s i) := by
  rcases hI with ⟨hCount,hWire,hGs,hOut⟩
  let N := (encList encRawSparseInstruction input).length
  have hInput := length_le_length_encList encRawSparseInstruction input
  have hPrefixLength := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hPrefixLength
  have hConsumed : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.1.length ≤ 2*N := hCount.trans (Nat.mul_le_mul_left 2 hConsumed)
  have hMem : i∈input := hPrefix.subset (by simp)
  have hInstr : (encRawSparseInstruction i).length ≤ N :=
    member_encoded_length_le encRawSparseInstruction input i hMem
  have hGrowGs := raw_sparse_instruction_gate_growth s i N hWire hCountN hInstr
  have hGrowOut := raw_sparse_instruction_output_growth s i N hWire hCountN
  refine ⟨?_,raw_sparse_instruction_wire_bound s i hWire,?_,?_⟩
  · have h := raw_sparse_instruction_gate_count s i
    simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.1).length+64*(N+1) := hGrowGs
      _ ≤ 64*consumed.length*(N+1)+64*(N+1) := Nat.add_le_add_right hGs _
      _ = 64*(consumed.length+1)*(N+1) := by ring
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encNat s.2.2.2.2).length+64*(N+1) := hGrowOut
      _ ≤ 64*consumed.length*(N+1)+64*(N+1) := Nat.add_le_add_right hOut _
      _ = 64*(consumed.length+1)*(N+1) := by ring
lemma raw_sparse_fold_encoded_bound (input consumed : List RawSparseInstruction)
    (s : RawSparseBuildState) (hPrefix : consumed <+: input)
    (hI : rawSparseFoldInvariant input consumed s) :
    (encRawSparseBuildState s).length ≤
      1024*((encList encRawSparseInstruction input).length+1)^2 := by
  rcases hI with ⟨hCount,hWire,hGs,hOut⟩
  let N := (encList encRawSparseInstruction input).length
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans (length_le_length_encList encRawSparseInstruction input)
  have hCountN : s.1.length ≤ 2*N := hCount.trans (Nat.mul_le_mul_left 2 hc)
  have hSumBits := (raw_sparse_bits_length_le_self s.2.1).trans (hWire.1.trans hCountN)
  have hTermBits := (raw_sparse_bits_length_le_self s.2.2.1).trans (hWire.2.1.trans hCountN)
  have hBaseBits := (raw_sparse_bits_length_le_self s.2.2.2.1).trans (hWire.2.2.trans hCountN)
  have hScale : 64*consumed.length*(N+1) ≤ 64*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 64 hc)
  have hGs' := hGs.trans hScale
  have hOut' := hOut.trans hScale
  rw [raw_sparse_state_encoded_length]
  change _ ≤ 1024*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_sparse_instruction_step :
    ComputableTidilyInPolyTime (fun q : RawSparseBuildState × RawSparseInstruction =>
      rawSparseInstructionStep q.1 q.2)
      (encPair encRawSparseBuildState encRawSparseInstruction) encRawSparseBuildState := by
  have hs := fst encRawSparseBuildState encRawSparseInstruction
  have hi := snd encRawSparseBuildState encRawSparseInstruction
  have hGs := hs.fst'
  have hSum := hs.snd'.fst'
  have hTerm := hs.snd'.snd'.fst'
  have hBase := hs.snd'.snd'.snd'.fst'
  have hOut := hs.snd'.snd'.snd'.snd'
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  have h0g := listAppend' hGs (const [fullRawConstant []])
  have h0 := h0g.prod (hK.prod (hTerm.prod (hBase.prod hOut)))
  have h1g := listAppend' hGs
    (cons' (native_full_raw_constant.comp hi.snd'.snd'.fst') (const []))
  have h1 := h1g.prod (hSum.prod (hK.prod (hBase.prod hOut)))
  have h2g := listAppend' hGs
    (cons' (native_full_raw_variable.comp hi.snd'.fst') (const []))
  have h2 := h2g.prod (hSum.prod (hTerm.prod (hK.prod hOut)))
  have hMultiply := native_full_raw_operation.comp ((const 4).prod (hTerm.prod hBase))
  have hSquare := native_full_raw_operation.comp ((const 4).prod (hBase.prod hBase))
  have hBit := hi.snd'.snd'.snd'
  have hNext := hBit.cond (listAppend' hGs (cons' hMultiply (const []))) hGs
  have hNextTerm := hBit.cond hK hTerm
  have hNextBase := unary_to_binary.comp ((length_list encFullRawGate).comp hNext)
  have h3g := listAppend' hNext (cons' hSquare (const []))
  have h3 := h3g.prod (hSum.prod (hNextTerm.prod (hNextBase.prod hOut)))
  have hAdd := native_full_raw_operation.comp ((const 2).prod (hSum.prod hTerm))
  have h4g := listAppend' hGs (cons' hAdd (const []))
  have h4 := h4g.prod (hK.prod (hTerm.prod (hBase.prod hOut)))
  have h5out := listAppend' hOut (cons' hSum (const []))
  have h5 := hGs.prod (hSum.prod (hTerm.prod (hBase.prod h5out)))
  have hTag := hi.fst'
  have h := ite_decide (decide_eq' hTag (const 0)) h0
    (ite_decide (decide_eq' hTag (const 1)) h1
      (ite_decide (decide_eq' hTag (const 2)) h2
        (ite_decide (decide_eq' hTag (const 3)) h3
          (ite_decide (decide_eq' hTag (const 4)) h4
            (ite_decide (decide_eq' hTag (const 5)) h5 hs)))))
  apply h.of_enc_eq
  intro q
  rfl
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_sparse_instruction_run :
    ComputableTidilyInPolyTime rawSparseInstructionRun (encList encRawSparseInstruction)
      encRawSparseBuildState := by
  have h := foldl_spec (list:=id) (init:=fun _ : List RawSparseInstruction => rawSparseInitialState)
    (step:=rawSparseInstructionStep) (id' (encIn:=encList encRawSparseInstruction))
    (const rawSparseInitialState) native_raw_sparse_instruction_step rawSparseFoldInvariant
    raw_sparse_fold_initial raw_sparse_fold_preserve
    (PolyBounded.of_forall_le 1024 2 (fun _ => le_rfl)) raw_sparse_fold_encoded_bound
  exact h.1
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawSparseCompiledData (D : ℕ × RawSparseSystem) : FullRawCircuit :=
  let state := rawSparseInstructionRun (rawSparseSystemInstructions D.2)
  (D.1,(state.1,state.2.2.2.2))
def rawSparseWordConverter (x : Word) : Word :=
  let parts := rawSparseTaggedParts x
  [false]++parts.1++fullRawCircuitWord (rawSparseCompiledData parts.2)
lemma native_raw_sparse_compiled_data :
    ComputableTidilyInPolyTime rawSparseCompiledData
      (encPair encNat encRawSparseSystem) encFullRawCircuit := by
  have hArity := fst encNat encRawSparseSystem
  have hState := native_raw_sparse_instruction_run.comp
    (native_raw_sparse_system_instructions.comp (snd encNat encRawSparseSystem))
  exact hArity.prod (hState.fst'.prod hState.snd'.snd'.snd'.snd')
lemma native_raw_sparse_word_converter :
    ComputableTidilyInPolyTime rawSparseWordConverter encBits encBits := by
  have hCircuit := native_full_raw_circuit_word.comp
    (native_raw_sparse_compiled_data.comp native_raw_sparse_tagged_parts.snd')
  have hField := native_raw_sparse_tagged_parts.fst'
  have h := bitsAppend (bitsAppend (const [false]) hField) hCircuit
  exact h
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_sparse_system_program_typed {n : ℕ} (S : SparseSystem n)
    (gs : List (ArithmeticGate n)) (s a b : ℕ) (outputs : List ℕ) :
    ∃ s' a' b' : ℕ,
      (rawSparseSystemInstructions (rawSparseSystemOfTyped S)).foldl rawSparseInstructionStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,outputs)))) =
      let last := compileSparseOutputs S gs
      (last.1.map ArithmeticGate.fullRaw,(s',(a',(b',outputs++last.2)))) := by
  induction S generalizing gs s a b outputs with
  | nil =>
    refine ⟨s,a,b,?_⟩
    simp only [rawSparseSystemInstructions,rawSparseSystemOfTyped,List.map_nil,List.flatMap_nil,
      List.foldl_nil,compileSparseOutputs,List.append_nil]
  | cons terms rest ih =>
    obtain ⟨a1,b1,hHead⟩ := raw_sparse_output_program_typed terms gs s a b outputs
    simp only [rawSparseSystemInstructions,rawSparseSystemOfTyped,List.map_cons,List.flatMap_cons,
      List.foldl_append]
    rw [hHead]
    let next := compileSparseOutput terms gs
    obtain ⟨s1,a2,b2,hRest⟩ := ih next.1 next.2 a1 b1 (outputs++[next.2])
    refine ⟨s1,a2,b2,?_⟩
    simpa only [rawSparseSystemInstructions,rawSparseSystemOfTyped,compileSparseOutputs,
      List.append_assoc,List.singleton_append,next] using hRest
lemma raw_sparse_compiled_data_typed {n : ℕ} (S : SparseSystem n) :
    rawSparseCompiledData (n,rawSparseSystemOfTyped S)=(sparseToArithmeticCircuit S).fullRaw := by
  obtain ⟨s,a,b,hState⟩ := raw_sparse_system_program_typed S [] 0 0 0 []
  have hFinal : rawSparseInstructionRun (rawSparseSystemInstructions (rawSparseSystemOfTyped S))=
      ((sparseToArithmeticCircuit S).gates.map ArithmeticGate.fullRaw,
        (s,(a,(b,(sparseToArithmeticCircuit S).outputs)))) := by
    simpa only [rawSparseInstructionRun,rawSparseInitialState,sparseToArithmeticCircuit,
      List.map_nil,List.nil_append] using hState
  change (n,((rawSparseInstructionRun (rawSparseSystemInstructions (rawSparseSystemOfTyped S))).1,
    (rawSparseInstructionRun (rawSparseSystemInstructions (rawSparseSystemOfTyped S))).2.2.2.2))=_
  rw [hFinal]
  rfl
lemma uniform_sparse_circuit_encoding_proof :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (S : SparseSystem n),
        f ([true] ++ P.encode ++ encodeSparse S)=
          [false] ++ P.encode ++ (sparseToArithmeticCircuit S).encode := by
  refine ⟨rawSparseWordConverter,native_raw_sparse_word_converter,?_⟩
  intro P n S
  unfold rawSparseWordConverter
  rw [raw_sparse_tagged_parts_code]
  dsimp only
  rw [raw_sparse_compiled_data_typed,full_raw_circuit_word_typed]
end APSCounting893.Main
end Component_44

open APSCounting893.Main
theorem solution :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (S : SparseSystem n),
        f ([true] ++ P.encode ++ encodeSparse S)=
          [false] ++ P.encode ++ (sparseToArithmeticCircuit S).encode := by
  exact uniform_sparse_circuit_encoding_proof
