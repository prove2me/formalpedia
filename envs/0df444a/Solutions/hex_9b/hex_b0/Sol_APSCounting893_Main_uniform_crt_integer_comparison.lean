-- Prove2me | solution 1 for APSCounting893.Main.uniform_crt_integer_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:18:01.701412+00:00
-- url     : https://prove2.me/submissions/c0e1bfe6-5a13-447a-ab4b-4ea13478583e

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_10.hex_21.Def_APSCounting893_Main_CRTDyadicTerms
import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_e4.hex_dd.Thm_APSCounting893_Main_decoded_crt_inverse_coordinates
import Theorems.hex_6f.hex_8d.Thm_APSCounting893_Main_implicit_long_integer_sums_in_ch
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_a8.hex_32.Thm_APSCounting893_Main_padded_crt_dyadic_comparison_criterion
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_13.hex_21.Thm_APSCounting893_Main_prime_basis_from_short_graph
import Theorems.hex_7e.hex_b9.Thm_APSCounting893_Main_scaled_odd_rational_bit_polynomial_time
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_0b.hex_9f.Thm_APSCounting893_Main_uniform_dyadic_margin_comparison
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8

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
end Component_8

section Component_9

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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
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
end Component_13

section Component_14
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
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def pairedValueSource (left right : Word → Word) (z : Word) : Word :=
  if z.headD false then z.tail else if z.tail.headD false then right z.tail.tail else left z.tail.tail

def pairedValueFamily (F : Word → ℕ) (left right : Word → Word) (z : Word) : ℕ :=
  F (pairedValueSource left right z)

lemma native_pairedValueSource (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ComputableTidilyInPolyTime (pairedValueSource left right) encBits encBits := by
  have ht := bitsTail
  have hx := bitsTail.comp ht
  have hs := (headD (encA:=encBool) (encL:=encBits) false).comp ht
  have hm := headD (encA:=encBool) (encL:=encBits) false
  exact (hm.cond ht (hs.cond (hR.comp hx) (hL.comp hx))).of_enc_eq
    (fun z => by unfold pairedValueSource;rfl)

lemma AtCHLevel.paired_values {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (pairedValueFamily F left right)) := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hs := (native_pairedValueSource left right hL hR).comp hi.fst'
  have hphi := (optionSome (encPair encBits encNat)).comp (hs.prod hi.snd')
  exact hF.natural_bit_map (fun q => some (pairedValueSource left right q.1,q.2)) hphi (fun _ _ => rfl)

lemma pairedValueFamily_carry (F : Word → ℕ) (left right : Word → Word) (x : Word) :
    pairedValueFamily F left right (true::x)=F x := by
  simp only [pairedValueFamily,pairedValueSource,List.headD_cons,List.tail_cons,ite_true]
lemma pairedValueFamily_left (F : Word → ℕ) (left right : Word → Word) (x : Word) :
    pairedValueFamily F left right (false::false::x)=F (left x) := by
  simp only [pairedValueFamily,pairedValueSource,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]
lemma pairedValueFamily_right (F : Word → ℕ) (left right : Word → Word) (x : Word) :
    pairedValueFamily F left right (false::true::x)=F (right x) := by
  simp only [pairedValueFamily,pairedValueSource,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,ite_true]

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma crt_comparison_data (C F : Word → ℕ) (j a b : ℕ)
    (hC : AtCHLevel j (NaturalGraphLanguage C))
    (hshort : ∀ q,(C q).bits.length ≤ polyBound a b q.length)
    (delta : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits)
    (hres : ∀ w p,p.Prime → C (delta (w,p))=F w%p)
    (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ∃ (K : Word → ℕ) (u v e f : ℕ),
      AtCHLevel (j+76) (NaturalGraphLanguage K) ∧
      (∀ q,(K q).bits.length ≤ polyBound e f q.length) ∧
      (∀ q,K (true::false::q)=C q) ∧
      (∀ w B p,¬(p.Prime ∧ p≠2 ∧ p≤B) → K (false::pairWord w (pairWord B.bits p.bits))=0) ∧
      (∀ w B p,p.Prime → p≠2 → p≤B →
        let z := false::pairWord w (pairWord B.bits p.bits)
        let W := polyBound u v z.length
        crtPackA W (K z)=pairedValueFamily F left right w%p ∧
          crtPackC W (K z)=crtOddPrimeCofactor B p%p ∧
          crtPackH W (K z)<p ∧
          ((crtOddPrimeCofactor B p%p)*crtPackH W (K z))%p=1 ∧ 0<K z) := by
  obtain ⟨H,deltaP,hHG,hH,hcopy,hco,hdeltaP,hprime⟩ :=
    prime_basis_from_short_graph C j a b hC hshort
  let deltaA := fun q : Word × ℕ => false::delta (pairedValueSource left right q.1,q.2)
  have hi := id' (encIn:=encPair encBits encNat)
  have hs := (native_pairedValueSource left right hL hR).comp hi.fst'
  have hdeltaA : ComputableTidilyInPolyTime deltaA (encPair encBits encNat) encBits :=
    bitsCons (const false) (hd.comp (hs.prod hi.snd'))
  have hresA : ∀ w p,p.Prime → H (deltaA (w,p))=pairedValueFamily F left right w%p := by
    intro w p hp
    change H (false::delta (pairedValueSource left right w,p))=_
    rw [hcopy,hres _ _ hp]
    rfl
  have hcoA : ∀ B p,p.Prime →
      H (true::pairWord (true::false::pairWord B.bits p.bits) p.bits)=crtOddPrimeCofactor B p%p := by
    intro B p hp
    exact hco B p p hp
  obtain ⟨K,u,v,e,f,hKG,hK,hKcopy,hzero,hdata⟩ :=
    decoded_crt_inverse_coordinates H (pairedValueFamily F left right) (j+65) (1+a) (max 1 b)
      hHG hH deltaA hdeltaA hresA hcoA deltaP hdeltaP hprime
  refine ⟨K,u,v,e,f,by simpa only [Nat.add_assoc] using hKG,hK,?_,hzero,hdata⟩
  intro q
  rw [hKcopy,hcopy]

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_17

section Component_18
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
    by_cases hq : q<2^p
    · have hw := h (Cslib.BitString.lowBits p q) (Cslib.BitString.length_lowBits _ _)
      simpa only [ofBits_eq_lsbValue,Cslib.BitString.lsbValue_lowBits hq] using hw
    · have hpq : p≤q := by
        have hpp : p≤2^p := Nat.lt_two_pow_self.le
        omega
      have haa : a<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using ha.trans hpq))
      have hbb : b<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb.trans hpq))
      rw [Nat.testBit_eq_false_of_lt haa,Nat.testBit_eq_false_of_lt hbb]

lemma graph_bit_clock_bounds (F : Word → ℕ) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length≤polyBound a b x.length) (z : Word) :
    (F (Turing.MultiTapeTM.unframe z)).bits.length≤polyBound (a+1) (b+1) z.length ∧
      (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤polyBound (a+1) (b+1) z.length := by
  have hlen := length_unframe_add_dropFrame_le z
  have hword := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame z)
  have hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤(Turing.MultiTapeTM.dropFrame z).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hword
  have hp : z.length+1≤(z.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=z.length+1) (by omega) (show 1≤b+1 by omega)
  have hpow : ((Turing.MultiTapeTM.unframe z).length+1)^b≤(z.length+1)^(b+1) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  constructor
  · apply (hF _).trans
    change a*((Turing.MultiTapeTM.unframe z).length+1)^b≤(a+1)*(z.length+1)^(b+1)
    exact Nat.mul_le_mul (Nat.le_succ a) hpow
  · apply hv.trans
    change _≤(a+1)*(z.length+1)^(b+1)
    nlinarith

end APSCounting893.Main
end Component_18

section Component_19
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
end Component_19

section Component_20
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
end Component_20

section Component_21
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
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def naturalLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let witnessWord := Turing.MultiTapeTM.dropFrame z
  if ofBits (Turing.MultiTapeTM.dropFrame whole)<ofBits witnessWord then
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
      ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w ∧
        F (Turing.MultiTapeTM.unframe z)=ofBits w := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalLessQuery,unframe_frame_append,dropFrame_frame_append]
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w
  · simp [h,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp [h,taggedOracle]

end APSCounting893.Main
end Component_22

section Component_23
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
  if r+s≤w.length ∧ (w.drop (r+s)).all (!·)=true then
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
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_crtPackA {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackA (W x) (v x)) encA encNat :=
  (binary_mod' hv (binary_two_pow.comp hW)).of_enc_eq
    (fun x => by unfold crtPackA;rfl)

lemma native_crtPackC {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackC (W x) (v x)) encA encNat := by
  have hU := binary_two_pow.comp hW
  exact (binary_mod' (binary_div' hv hU) hU).of_enc_eq
    (fun x => by unfold crtPackC;rfl)

lemma native_crtPackH {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackH (W x) (v x)) encA encNat := by
  have hU := binary_two_pow.comp hW
  exact (binary_div' hv (binary_mul' hU hU)).of_enc_eq
    (fun x => by unfold crtPackH;rfl)

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def crtScaledBitFunction : ℕ × (ℕ × (ℕ × ℕ)) → Bool :=
  Classical.choose scaled_odd_rational_bit_polynomial_time
noncomputable def scaledRationalBit (a p H q : ℕ) : Bool := crtScaledBitFunction (a,p,H,q)
lemma scaledRationalBit_correct (a p H q : ℕ) (hp : Odd p) :
    scaledRationalBit a p H q=(a*2^H/p).testBit q :=
  (Classical.choose_spec scaled_odd_rational_bit_polynomial_time).2 a p H q hp
lemma native_scaledRationalBit : ComputableTidilyInPolyTime
    (fun x : ℕ × (ℕ × (ℕ × ℕ)) => scaledRationalBit x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encNat (encPair encNat (encPair encNat encNat))) encBool :=
  (Classical.choose_spec scaled_odd_rational_bit_polynomial_time).1.tidy
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

noncomputable def crtDyadicBit (u v : ℕ) (q : Word × (ℕ × ℕ)) : Bool :=
  let z := q.1
  let k := q.2.1
  let i := q.2.2
  if (crtDyadicContext z).headD false then
    if crtDyadicIndex z=0 then k.testBit i else false
  else if k=0 then false
  else scaledRationalBit (crtPackA (crtDyadicWidth u v z) k*crtPackH (crtDyadicWidth u v z) k)
    (crtDyadicIndex z) (crtDyadicH z) i

lemma crtDyadicBit_correct (K : Word → ℕ) (u v : ℕ)
    (hodd : ∀ z,(crtDyadicContext z).headD false=false →
      K (crtDyadicSource z)≠0 → Odd (crtDyadicIndex z)) (z : Word) (i : ℕ) :
    crtDyadicBit u v (z,(K (crtDyadicSource z),i))=(crtDyadicTerm K u v z).testBit i := by
  unfold crtDyadicBit crtDyadicTerm
  dsimp only
  cases hm : (crtDyadicContext z).headD false
  · simp only [Bool.false_eq_true,ite_false]
    by_cases hk : K (crtDyadicSource z)=0
    · simp only [if_pos hk,Nat.zero_testBit]
    · rw [if_neg hk,if_neg hk]
      exact scaledRationalBit_correct _ _ _ _ (hodd z hm hk)
  · simp only [ite_true]
    by_cases hi : crtDyadicIndex z=0 <;> simp only [hi,ite_true,ite_false]
    all_goals simp only [Nat.zero_testBit]

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] crtDyadicContext crtDyadicIndex crtDyadicPayload crtDyadicX
  crtDyadicB crtDyadicH crtDyadicDataWord crtDyadicSource crtDyadicWidth crtDyadicBit

lemma native_crtDyadicContext : ComputableTidilyInPolyTime crtDyadicContext encBits encBits :=
  ComputableTidilyInPolyTime.unframe.of_enc_eq (fun _ => by unfold crtDyadicContext;rfl)
lemma native_crtDyadicIndex : ComputableTidilyInPolyTime crtDyadicIndex encBits encNat :=
  (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame).of_enc_eq (fun _ => by unfold crtDyadicIndex;rfl)
lemma native_crtDyadicPayload : ComputableTidilyInPolyTime crtDyadicPayload encBits encBits :=
  (bitsTail.comp native_crtDyadicContext).of_enc_eq (fun _ => by unfold crtDyadicPayload;rfl)
lemma native_crtDyadicX : ComputableTidilyInPolyTime crtDyadicX encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp native_crtDyadicPayload).of_enc_eq
    (fun _ => by unfold crtDyadicX;rfl)
lemma native_crtDyadicB : ComputableTidilyInPolyTime crtDyadicB encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp
    (ComputableTidilyInPolyTime.dropFrame.comp native_crtDyadicPayload))).of_enc_eq
    (fun _ => by unfold crtDyadicB;rfl)
lemma native_crtDyadicH : ComputableTidilyInPolyTime crtDyadicH encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.dropFrame.comp native_crtDyadicPayload))).of_enc_eq
    (fun _ => by unfold crtDyadicH;rfl)
lemma native_crtDyadicDataWord : ComputableTidilyInPolyTime crtDyadicDataWord encBits encBits := by
  have hbp := bitsAppend ((bitsFrame encBits).comp (natBits.comp native_crtDyadicB))
    (natBits.comp native_crtDyadicIndex)
  exact (bitsCons (const false) (bitsAppend ((bitsFrame encBits).comp native_crtDyadicX)
    hbp)).of_enc_eq (fun _ => by unfold crtDyadicDataWord;rfl)
lemma native_crtDyadicSource : ComputableTidilyInPolyTime crtDyadicSource encBits encBits := by
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp native_crtDyadicContext
  exact (hm.cond native_crtDyadicPayload native_crtDyadicDataWord).of_enc_eq
    (fun _ => by unfold crtDyadicSource;rfl)
lemma native_crtDyadicWidth (u v : ℕ) : ComputableTidilyInPolyTime (crtDyadicWidth u v) encBits encUnary :=
  ((native_polyBound_unary u v).comp (length_bits.comp native_crtDyadicDataWord)).of_enc_eq
    (fun _ => by unfold crtDyadicWidth;rfl)

lemma native_crtDyadicBit (u v : ℕ) :
    ComputableTidilyInPolyTime (crtDyadicBit u v) (encPair encBits (encPair encNat encNat)) encBool := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hz := hi.fst'
  have hk := hi.snd'.fst'
  have hbit := hi.snd'.snd'
  have hW := (native_crtDyadicWidth u v).comp hz
  have hA := native_crtPackA hW hk
  have hI := native_crtPackH hW hk
  have hrat := native_scaledRationalBit.comp ((binary_mul' hA hI).prod
    ((native_crtDyadicIndex.comp hz).prod ((native_crtDyadicH.comp hz).prod hbit)))
  have hcarry := ite_decide (decide_eq' (native_crtDyadicIndex.comp hz) (const 0))
    (native_binary_bit_read.comp (hk.prod hbit)) (const false)
  have hcompute := ite_decide (decide_eq' hk (const 0)) (const false) hrat
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp (native_crtDyadicContext.comp hz)
  exact (hm.cond hcarry hcompute).of_enc_eq (fun _ => by unfold crtDyadicBit;rfl)

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma crtOddPrimeModuli_mem {B p : ℕ} :
    p ∈ crtOddPrimeModuli B ↔ p ≤ B ∧ p.Prime ∧ p≠2 := by
  simp only [crtOddPrimeModuli,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma crtOddPrimeCofactor_zero (B : ℕ) : crtOddPrimeCofactor B 0=crtOddPrimeProduct B := by
  unfold crtOddPrimeCofactor crtOddPrimeProduct
  rw [Finset.erase_eq_of_notMem]
  intro h
  exact (show ¬Nat.Prime 0 by decide) (crtOddPrimeModuli_mem.mp h).2.1

lemma crtOddPrimeCofactor_identity {B p : ℕ} (hp : p ∈ crtOddPrimeModuli B) :
    p*crtOddPrimeCofactor B p=crtOddPrimeProduct B :=
  Finset.mul_prod_erase (crtOddPrimeModuli B) (fun q => q) hp

lemma crtOddPrimeCofactor_coprime (B p : ℕ) (hp : p.Prime) :
    p.Coprime (crtOddPrimeCofactor B p) := by
  unfold crtOddPrimeCofactor
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
  have hqp := (crtOddPrimeModuli_mem.mp hmem).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have he : p=q := (hqp.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  exact hne he.symm

lemma crtOddPrimeProduct_large (H : ℕ) :
    2^H ≤ crtOddPrimeProduct (crtPrimeGrid H) := by
  have hc : H ≤ (crtOddPrimeModuli (crtPrimeGrid H)).card := by
    simpa only [crtOddPrimeModuli,crtPrimeGrid,oddPrimeCount] using polynomial_odd_prime_supply H
  apply (Nat.pow_le_pow_right (by decide) hc).trans
  unfold crtOddPrimeProduct
  have hh := Finset.prod_le_prod' (s:=crtOddPrimeModuli (crtPrimeGrid H))
    (f:=fun _ => (2 : ℕ)) (g:=fun p => p)
    (fun p hp => (crtOddPrimeModuli_mem.mp hp).2.1.two_le)
  simpa only [Finset.prod_const] using hh

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtPrecision (B : ℕ) : ℕ := 4*(B+2)^2

lemma crtOddPrimeModuli_card_le (B : ℕ) : (crtOddPrimeModuli B).card ≤ B+1 := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma crtOddPrimeProduct_pos (B : ℕ) : 0 < crtOddPrimeProduct B := by
  unfold crtOddPrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact (crtOddPrimeModuli_mem.mp hp).2.1.pos

lemma crtOddPrimeProduct_upper (B : ℕ) : crtOddPrimeProduct B ≤ 2^((B+1)^2) := by
  have hb : ∀ p ∈ crtOddPrimeModuli B,p ≤ 2^(B+1) := by
    intro p hp
    exact ((crtOddPrimeModuli_mem.mp hp).1.trans (Nat.le_succ B)).trans Nat.lt_two_pow_self.le
  have hh := Finset.prod_le_pow_card (crtOddPrimeModuli B) (fun p => p) (2^(B+1)) hb
  apply hh.trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [pow_two] using Nat.mul_le_mul_left (B+1) (crtOddPrimeModuli_card_le B)

lemma crtPrecision_sufficient (B : ℕ) :
    2*crtOddPrimeProduct B*((crtOddPrimeModuli B).card+1) < 2^crtPrecision B := by
  have hc : (crtOddPrimeModuli B).card+1 ≤ 2^(B+2) :=
    (Nat.add_le_add_right (crtOddPrimeModuli_card_le B) 1).trans Nat.lt_two_pow_self.le
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (crtOddPrimeProduct_upper B)) hc
  have he : 2*2^((B+1)^2)*2^(B+2)=2^((B+1)^2+B+3) := by
    change (2 : ℕ)^1*2^((B+1)^2)*2^(B+2)=_
    rw [←pow_add,←pow_add]
    congr 1
    omega
  rw [he] at hh
  apply hh.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  unfold crtPrecision
  nlinarith

lemma native_crtPrecision : ComputableTidilyInPolyTime crtPrecision encNat encNat := by
  have ht := binary_add' (id' (encIn:=encNat)) (const 2)
  exact (binary_mul' (const 4) (binary_mul' ht ht)).of_enc_eq
    (fun B => by unfold crtPrecision;congr 1;ring)

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main

lemma crt_padded_precision_bound (B r : ℕ) :
    2*crtOddPrimeProduct B*(2^r+1)<2^(4*(B+2)^2+r+3) := by
  have hM := crtOddPrimeProduct_upper B
  have hN : 2^r+1 ≤ 2^(r+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow r 2 (by decide)
    omega
  have hup : 2*crtOddPrimeProduct B*(2^r+1) ≤ 2^((B+1)^2+r+2) := by
    calc
      _ ≤ 2*2^((B+1)^2)*2^(r+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM) hN
      _ = 2^((B+1)^2+r+2) := by
        change 2^1*2^((B+1)^2)*2^(r+1)=_
        rw [←pow_add,←pow_add]
        congr 1
        omega
  have hs : (B+1)^2 ≤ (B+2)^2 := Nat.pow_le_pow_left (by omega) 2
  exact hup.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def crtOuterWord (ctx : Word) : Word := Turing.MultiTapeTM.unframe ctx.tail
def crtOuterBound (ctx : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame ctx.tail)
def crtOuterIndexWidth (ctx : Word) : ℕ := polyBound 2 1 ctx.length
def crtOuterPrecision (ctx : Word) : ℕ := 4*(crtOuterBound ctx+2)^2+crtOuterIndexWidth ctx+3

def crtPrecisionTermMap (z : Word) : Word :=
  let ctx := Turing.MultiTapeTM.unframe z
  if ctx.headD false then z
  else Turing.MultiTapeTM.frame
    (false::pairWord (crtOuterWord ctx)
      (pairWord (crtOuterBound ctx).bits (crtOuterPrecision ctx).bits))++Turing.MultiTapeTM.dropFrame z

def crtComputedPrecisionTerm (K : Word → ℕ) (u v : ℕ) (z : Word) : ℕ :=
  crtDyadicTerm K u v (crtPrecisionTermMap z)

lemma crtPrecisionTermMap_carry (q i : Word) :
    crtPrecisionTermMap (Turing.MultiTapeTM.frame (true::q)++i)=Turing.MultiTapeTM.frame (true::q)++i := by
  simp only [crtPrecisionTermMap,unframe_frame_append,List.headD_cons,ite_true]

lemma crtPrecisionTermMap_compute (q i : Word) :
    crtPrecisionTermMap (Turing.MultiTapeTM.frame (false::q)++i)=
      Turing.MultiTapeTM.frame (false::pairWord (crtOuterWord (false::q))
        (pairWord (crtOuterBound (false::q)).bits (crtOuterPrecision (false::q)).bits))++i := by
  simp only [crtPrecisionTermMap,unframe_frame_append,dropFrame_frame_append,List.headD_cons,
    Bool.false_eq_true,ite_false]

lemma crtOuter_decode (w : Word) (B : ℕ) :
    crtOuterWord (false::pairWord w B.bits)=w ∧ crtOuterBound (false::pairWord w B.bits)=B := by
  simp only [crtOuterWord,crtOuterBound,List.tail_cons,unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits,and_self]

lemma crtOuter_index_covers (w : Word) (B : ℕ) :
    B < 2^crtOuterIndexWidth (false::pairWord w B.bits) := by
  have hlen := length_unframe_add_dropFrame_le (pairWord w B.bits)
  rw [dropFrame_pairWord] at hlen
  have hB : B < 2^B.bits.length := by
    simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt B.bits
  apply hB.trans_le
  apply Nat.pow_le_pow_right (by decide)
  simp only [crtOuterIndexWidth,polyBound,pow_one,List.length_cons]
  omega

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crtDyadic_odd_of_basis_default (K : Word → ℕ)
    (hzero : ∀ x B p,¬(p.Prime ∧ p≠2 ∧ p≤B) →
      K (false::pairWord x (pairWord B.bits p.bits))=0)
    (z : Word) (hm : (crtDyadicContext z).headD false=false)
    (hk : K (crtDyadicSource z)≠0) : Odd (crtDyadicIndex z) := by
  have hp : (crtDyadicIndex z).Prime ∧ crtDyadicIndex z≠2 ∧ crtDyadicIndex z ≤ crtDyadicB z := by
    by_contra hn
    have hz := hzero (crtDyadicX z) (crtDyadicB z) (crtDyadicIndex z) hn
    apply hk
    simpa only [crtDyadicSource,crtDyadicDataWord,hm,Bool.false_eq_true,ite_false] using hz
  exact hp.1.odd_of_ne_two hp.2.1

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPack_decode (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) :
    crtPackA W (crtPack W a c h)=a ∧
      crtPackC W (crtPack W a c h)=c ∧ crtPackH W (crtPack W a c h)=h := by
  have hu : 0 < 2^W := by positivity
  have hd : crtPack W a c h/2^W=c+2^W*h := by
    unfold crtPack
    rw [Nat.add_mul_div_left a (c+2^W*h) hu,Nat.div_eq_of_lt ha,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [crtPackA,crtPack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · rw [crtPackC,hd]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  · rw [crtPackH,←Nat.div_div_eq_div_mul,hd,
      Nat.add_mul_div_left c h hu,Nat.div_eq_of_lt hc,zero_add]

lemma crtPack_reconstruct (W v : ℕ) :
    crtPack W (crtPackA W v) (crtPackC W v) (crtPackH W v)=v := by
  unfold crtPack crtPackA crtPackC crtPackH
  rw [←Nat.div_div_eq_div_mul,Nat.mod_add_div,Nat.mod_add_div]

lemma crtPack_fields_injective (W v w : ℕ)
    (ha : crtPackA W v=crtPackA W w) (hc : crtPackC W v=crtPackC W w)
    (hh : crtPackH W v=crtPackH W w) : v=w := by
  rw [←crtPack_reconstruct W v,←crtPack_reconstruct W w,ha,hc,hh]

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crtDyadicTerm_decoded (K F : Word → ℕ) (u v : ℕ)
    (hdata : ∀ x B p,p.Prime → p≠2 → p≤B →
      let z := false::pairWord x (pairWord B.bits p.bits)
      let W := polyBound u v z.length
      crtPackA W (K z)=F x%p ∧ crtPackH W (K z)<p ∧
        ((crtOddPrimeCofactor B p%p)*crtPackH W (K z))%p=1 ∧ 0<K z)
    (x : Word) (B H p : ℕ) (i : Word) (hindex : ofBits i=p)
    (hp : p.Prime) (hp2 : p≠2) (hpB : p≤B) :
    let z := Turing.MultiTapeTM.frame (false::pairWord x (pairWord B.bits H.bits))++i
    crtDyadicTerm K u v z=
      ((F x%p)*crtPackH (polyBound u v (false::pairWord x (pairWord B.bits p.bits)).length)
        (K (false::pairWord x (pairWord B.bits p.bits))))*2^H/p := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  have hfields := hdata x B p hp hp2 hpB
  have hk : K (false::pairWord x (pairWord B.bits p.bits))≠0 := by omega
  dsimp only
  simp only [crtDyadicTerm,crtDyadicSource,crtDyadicContext,crtDyadicPayload,crtDyadicDataWord,
    crtDyadicX,crtDyadicB,crtDyadicIndex,crtDyadicH,crtDyadicWidth,
    unframe_frame_append,dropFrame_frame_append,unframe_pairWord,dropFrame_pairWord,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,hbits,hindex,if_neg hk,hfields.1]

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

def crtInverseAt (K : Word → ℕ) (u v : ℕ) (w : Word) (B p : ℕ) : ℕ :=
  crtPackH (polyBound u v (false::pairWord w (pairWord B.bits p.bits)).length)
    (K (false::pairWord w (pairWord B.bits p.bits)))

lemma crtPrecisionTermMap_code (w i : Word) (B : ℕ) :
    crtPrecisionTermMap (Turing.MultiTapeTM.frame (false::pairWord w B.bits)++i)=
      Turing.MultiTapeTM.frame (false::pairWord w (pairWord B.bits
        (crtOuterPrecision (false::pairWord w B.bits)).bits))++i := by
  rw [crtPrecisionTermMap_compute,(crtOuter_decode w B).1,(crtOuter_decode w B).2]

lemma crtDyadicTerm_zero_of_data_zero (K : Word → ℕ) (u v : ℕ)
    (w i : Word) (B H p : ℕ) (hi : ofBits i=p)
    (hk : K (false::pairWord w (pairWord B.bits p.bits))=0) :
    crtDyadicTerm K u v
      (Turing.MultiTapeTM.frame (false::pairWord w (pairWord B.bits H.bits))++i)=0 := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtDyadicTerm,crtDyadicSource,crtDyadicContext,crtDyadicPayload,crtDyadicDataWord,
    crtDyadicX,crtDyadicB,crtDyadicIndex,unframe_frame_append,dropFrame_frame_append,
    unframe_pairWord,dropFrame_pairWord,List.headD_cons,List.tail_cons,
    Bool.false_eq_true,ite_false,hi,hbits,hk,ite_true]

lemma crtComputedPrecisionTerm_zero (K : Word → ℕ) (u v : ℕ)
    (w i : Word) (B p : ℕ) (hi : ofBits i=p)
    (hk : K (false::pairWord w (pairWord B.bits p.bits))=0) :
    crtComputedPrecisionTerm K u v (Turing.MultiTapeTM.frame (false::pairWord w B.bits)++i)=0 := by
  rw [crtComputedPrecisionTerm,crtPrecisionTermMap_code]
  exact crtDyadicTerm_zero_of_data_zero K u v w i B _ p hi hk

lemma crtComputedPrecisionTerm_basis (K F : Word → ℕ) (u v : ℕ)
    (hdata : ∀ x B p,p.Prime → p≠2 → p≤B →
      let z := false::pairWord x (pairWord B.bits p.bits)
      let W := polyBound u v z.length
      crtPackA W (K z)=F x%p ∧ crtPackH W (K z)<p ∧
        ((crtOddPrimeCofactor B p%p)*crtPackH W (K z))%p=1 ∧ 0<K z)
    (w i : Word) (B p : ℕ) (hi : ofBits i=p) (hp : p.Prime) (hp2 : p≠2) (hpB : p≤B) :
    crtComputedPrecisionTerm K u v (Turing.MultiTapeTM.frame (false::pairWord w B.bits)++i)=
      ((F w%p)*crtInverseAt K u v w B p)*2^crtOuterPrecision (false::pairWord w B.bits)/p := by
  rw [crtComputedPrecisionTerm,crtPrecisionTermMap_code]
  exact crtDyadicTerm_decoded K F u v hdata w B _ p i hi hp hp2 hpB

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] crtOuterWord crtOuterBound crtOuterIndexWidth crtOuterPrecision crtPrecisionTermMap

lemma native_crtOuterWord : ComputableTidilyInPolyTime crtOuterWord encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp bitsTail).of_enc_eq (fun _ => by unfold crtOuterWord;rfl)
lemma native_crtOuterBound : ComputableTidilyInPolyTime crtOuterBound encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp bitsTail)).of_enc_eq
    (fun _ => by unfold crtOuterBound;rfl)
lemma native_crtOuterIndexWidth : ComputableTidilyInPolyTime crtOuterIndexWidth encBits encUnary :=
  ((native_polyBound_unary 2 1).comp length_bits).of_enc_eq (fun _ => by unfold crtOuterIndexWidth;rfl)
lemma native_crtOuterPrecision : ComputableTidilyInPolyTime crtOuterPrecision encBits encNat := by
  have hB := binary_add' native_crtOuterBound (const 2)
  have hsq := binary_mul' (const 4) (binary_mul' hB hB)
  have hr := unary_to_binary.comp native_crtOuterIndexWidth
  exact (binary_add' (binary_add' hsq hr) (const 3)).of_enc_eq
    (fun _ => by unfold crtOuterPrecision;dsimp only [Function.comp_apply];congr 2;ring)
lemma native_crtPrecisionTermMap : ComputableTidilyInPolyTime crtPrecisionTermMap encBits encBits := by
  have hc := ComputableTidilyInPolyTime.unframe
  have hw := native_crtOuterWord.comp hc
  have hb := natBits.comp (native_crtOuterBound.comp hc)
  have hh := natBits.comp (native_crtOuterPrecision.comp hc)
  have hpair := bitsAppend ((bitsFrame encBits).comp hb) hh
  have hctx := bitsCons (const false) (bitsAppend ((bitsFrame encBits).comp hw) hpair)
  have hcompute := bitsAppend ((bitsFrame encBits).comp hctx) ComputableTidilyInPolyTime.dropFrame
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hc
  exact (hm.cond (id' (encIn:=encBits)) hcompute).of_enc_eq (fun _ => by unfold crtPrecisionTermMap;rfl)

lemma AtCHLevel.crt_computed_precision_term_bits {K : Word → ℕ} {j : ℕ} (u v : ℕ)
    (hK : AtCHLevel j (NaturalBitLanguage (crtDyadicTerm K u v))) :
    AtCHLevel (j+2) (NaturalBitLanguage (crtComputedPrecisionTerm K u v)) := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hm := native_crtPrecisionTermMap.comp hi.fst'
  have hphi := (optionSome (encPair encBits encNat)).comp (hm.prod hi.snd')
  exact hK.natural_bit_map (fun q => some (crtPrecisionTermMap q.1,q.2)) hphi (fun _ _ => rfl)

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma AtCHLevel.crt_dyadic_term_bits (K : Word → ℕ) (j e f u v : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage K))
    (hK : ∀ x,(K x).bits.length ≤ polyBound e f x.length)
    (hodd : ∀ z,(crtDyadicContext z).headD false=false →
      K (crtDyadicSource z)≠0 → Odd (crtDyadicIndex z)) :
    AtCHLevel (j+3) (NaturalBitLanguage (crtDyadicTerm K u v)) :=
  hG.short_graph_native_bit_transform e f hK crtDyadicSource (crtDyadicBit u v)
    native_crtDyadicSource (native_crtDyadicBit u v) (crtDyadicBit_correct K u v hodd)

lemma crtDyadicTerm_carry (K : Word → ℕ) (u v : ℕ) (q i : Word) :
    crtDyadicTerm K u v (Turing.MultiTapeTM.frame (true::q)++i)=
      if ofBits i=0 then K q else 0 := by
  simp only [crtDyadicTerm,crtDyadicSource,crtDyadicContext,crtDyadicPayload,crtDyadicIndex,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,List.tail_cons,ite_true]

lemma crtDyadicSum_carry (K : Word → ℕ) (u v a b : ℕ) (q : Word) :
    indexedNaturalSum (crtDyadicTerm K u v) a b (true::q)=K q := by
  classical
  let r := polyBound a b (true::q).length
  let i0 : Fin (2^r) := ⟨0,by positivity⟩
  change (∑ i : Fin (2^r),crtDyadicTerm K u v
    (Turing.MultiTapeTM.frame (true::q)++lowBits r i.val))=K q
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
  · rw [crtDyadicTerm_carry]
    simp only [ofBits_eq_lsbValue,lsbValue_lowBits i0.isLt,i0,ite_true]
  · intro i hi hne
    rw [crtDyadicTerm_carry,if_neg]
    intro hz
    have hv : ofBits (lowBits r i.val)=i.val := by
      simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits i.isLt
    apply hne
    apply Fin.ext
    change i.val=0
    omega


end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma crtComputedPrecisionTerm_carry (K : Word → ℕ) (u v : ℕ) (q i : Word) :
    crtComputedPrecisionTerm K u v (Turing.MultiTapeTM.frame (true::q)++i)=
      if ofBits i=0 then K q else 0 := by
  rw [crtComputedPrecisionTerm,crtPrecisionTermMap_carry,crtDyadicTerm_carry]

lemma crtComputedPrecisionSum_carry (K : Word → ℕ) (u v : ℕ) (q : Word) :
    indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1 (true::q)=K q := by
  classical
  let r := polyBound 2 1 (true::q).length
  let i0 : Fin (2^r) := ⟨0,by positivity⟩
  change (∑ i : Fin (2^r),crtComputedPrecisionTerm K u v
    (Turing.MultiTapeTM.frame (true::q)++lowBits r i.val))=K q
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
  · rw [crtComputedPrecisionTerm_carry]
    simp only [ofBits_eq_lsbValue,lsbValue_lowBits i0.isLt,i0,ite_true]
  · intro i hi hne
    rw [crtComputedPrecisionTerm_carry,if_neg]
    intro hz
    have hv : ofBits (lowBits r i.val)=i.val := by
      simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits i.isLt
    apply hne
    apply Fin.ext
    change i.val=0
    omega

lemma AtCHLevel.crt_computed_precision_sums (K : Word → ℕ) (j e f u v : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage K))
    (hK : ∀ x,(K x).bits.length ≤ polyBound e f x.length)
    (hzero : ∀ x B p,¬(p.Prime ∧ p≠2 ∧ p≤B) →
      K (false::pairWord x (pairWord B.bits p.bits))=0) :
    AtCHLevel (j+27) (NaturalBitLanguage (indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1)) := by
  have hodd := crtDyadic_odd_of_basis_default K hzero
  have hold := AtCHLevel.crt_dyadic_term_bits K j e f u v hG hK hodd
  have hmap := hold.crt_computed_precision_term_bits u v
  have hsum := implicit_long_integer_sums_in_ch (crtComputedPrecisionTerm K u v) (j+3+2) 2 1 hmap
  simpa only [Nat.add_assoc] using hsum

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma coprime_bounded_inverse (a p : ℕ) (hp : 0 < p) (hc : Nat.Coprime a p) :
    ∃ h : ℕ,h<p ∧ (a*h)%p=1%p := by
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a p).mpr hc
  refine ⟨(↑(u⁻¹) : ZMod p).val,ZMod.val_lt _,?_⟩
  have hh : ((a*(↑(u⁻¹) : ZMod p).val : ℕ) : ZMod p)=(1 : ZMod p) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [←hu]
    exact Units.mul_inv u
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa only [Nat.cast_one] using hh)

lemma coprime_basis_inverses {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i,0 < p i)
    (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j))) :
    ∃ h : ι → ℕ,∀ i,h i<p i ∧
      ((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i) := by
  have he (i : ι) : ∃ h : ℕ,h<p i ∧
      ((∏ j ∈ Finset.univ.erase i,p j)*h)%(p i)=1%(p i) := by
    apply coprime_bounded_inverse _ _ (hp i)
    apply Nat.Coprime.prod_left
    intro j hj
    exact hco (Finset.mem_erase.mp hj).1
  exact Classical.axiom_of_choice he

end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtCofactor_inverse_exists (B p : ℕ) (hp : p.Prime) :
    ∃ h : ℕ,h < p ∧ ((crtOddPrimeCofactor B p%p)*h)%p=1 := by
  obtain ⟨h,hh,he⟩ := coprime_bounded_inverse (crtOddPrimeCofactor B p) p hp.pos
    (crtOddPrimeCofactor_coprime B p hp).symm
  refine ⟨h,hh,?_⟩
  rw [Nat.mod_mul_mod]
  simpa only [Nat.mod_eq_of_lt hp.one_lt] using he

lemma crtCofactor_inverse_unique (B p h₁ h₂ : ℕ) (hp : p.Prime)
    (h₁p : h₁ < p) (h₂p : h₂ < p)
    (h₁i : ((crtOddPrimeCofactor B p%p)*h₁)%p=1)
    (h₂i : ((crtOddPrimeCofactor B p%p)*h₂)%p=1) : h₁=h₂ := by
  rw [Nat.mod_mul_mod] at h₁i h₂i
  have hm : crtOddPrimeCofactor B p*h₁ ≡ crtOddPrimeCofactor B p*h₂ [MOD p] :=
    h₁i.trans h₂i.symm
  have hg : Nat.gcd p (crtOddPrimeCofactor B p)=1 := crtOddPrimeCofactor_coprime B p hp
  exact (Nat.ModEq.cancel_left_of_coprime hg hm).eq_of_lt_of_lt h₁p h₂p

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

def CRTDecodedData (K F : Word → ℕ) (u v : ℕ) : Prop :=
  ∀ w B p,p.Prime → p≠2 → p≤B →
    let z := false::pairWord w (pairWord B.bits p.bits)
    let W := polyBound u v z.length
    crtPackA W (K z)=F w%p ∧ crtPackH W (K z)<p ∧
      ((crtOddPrimeCofactor B p%p)*crtPackH W (K z))%p=1 ∧ 0<K z

lemma crtInverseAt_unique (K F : Word → ℕ) (u v : ℕ) (hdata : CRTDecodedData K F u v)
    (w₁ w₂ : Word) (B p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hpB : p≤B) :
    crtInverseAt K u v w₁ B p=crtInverseAt K u v w₂ B p := by
  have h₁ := hdata w₁ B p hp hp2 hpB
  have h₂ := hdata w₂ B p hp hp2 hpB
  exact crtCofactor_inverse_unique B p _ _ hp h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1

lemma crtComputedPrecisionSum_formula (K F : Word → ℕ) (u v : ℕ)
    (hdata : CRTDecodedData K F u v)
    (hzero : ∀ w B p,¬(p.Prime ∧ p≠2 ∧ p≤B) → K (false::pairWord w (pairWord B.bits p.bits))=0)
    (w : Word) (B : ℕ) :
    let ctx := false::pairWord w B.bits
    let r := crtOuterIndexWidth ctx
    let H := crtOuterPrecision ctx
    indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1 ctx=
      ∑ i : Fin (2^r),if i.val ∈ crtOddPrimeModuli B then
        ((F w%i.val)*crtInverseAt K u v w B i.val)*2^H/i.val else 0 := by
  dsimp only
  unfold indexedNaturalSum
  apply Finset.sum_congr rfl
  intro i _
  have hi : ofBits (lowBits (crtOuterIndexWidth (false::pairWord w B.bits)) i.val)=i.val := by
    simpa only [crtOuterIndexWidth,ofBits_eq_lsbValue] using lsbValue_lowBits i.isLt
  by_cases hm : i.val ∈ crtOddPrimeModuli B
  · rw [if_pos hm]
    have hp := crtOddPrimeModuli_mem.mp hm
    exact crtComputedPrecisionTerm_basis K F u v hdata w _ B i.val hi hp.2.1 hp.2.2 hp.1
  · rw [if_neg hm]
    have hn : ¬(i.val.Prime ∧ i.val≠2 ∧ i.val≤B) := by
      rintro ⟨hp,hp2,hpB⟩
      exact hm (crtOddPrimeModuli_mem.mpr ⟨hpB,hp,hp2⟩)
    exact crtComputedPrecisionTerm_zero K u v w _ B i.val hi (hzero w B i.val hn)

lemma crtOuter_width_same (w₁ w₂ : Word) (B : ℕ) (hlen : w₁.length=w₂.length) :
    crtOuterIndexWidth (false::pairWord w₁ B.bits)=crtOuterIndexWidth (false::pairWord w₂ B.bits) := by
  have hp : (pairWord w₁ B.bits).length=(pairWord w₂ B.bits).length := by
    change (Turing.MultiTapeTM.frame w₁++B.bits).length=(Turing.MultiTapeTM.frame w₂++B.bits).length
    simp only [List.length_append,length_frame,hlen]
  simp only [crtOuterIndexWidth,List.length_cons,hp]

lemma crtOuter_precision_same (w₁ w₂ : Word) (B : ℕ) (hlen : w₁.length=w₂.length) :
    crtOuterPrecision (false::pairWord w₁ B.bits)=crtOuterPrecision (false::pairWord w₂ B.bits) := by
  rw [crtOuterPrecision,crtOuterPrecision,(crtOuter_decode w₁ B).2,(crtOuter_decode w₂ B).2,
    crtOuter_width_same w₁ w₂ B hlen]

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_actual_dyadic_comparison (K F : Word → ℕ) (u v : ℕ)
    (hdata : CRTDecodedData K F u v)
    (hzero : ∀ w B p,¬(p.Prime ∧ p≠2 ∧ p≤B) → K (false::pairWord w (pairWord B.bits p.bits))=0)
    (w₁ w₂ : Word) (B : ℕ) (hlen : w₁.length=w₂.length)
    (hX : F w₁ < crtOddPrimeProduct B) (hY : F w₂ < crtOddPrimeProduct B) :
    let ctx₁ := false::pairWord w₁ B.bits
    let ctx₂ := false::pairWord w₂ B.bits
    let N := 2^crtOuterIndexWidth ctx₁
    let H := crtOuterPrecision ctx₁
    let S := indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1
    F w₁ < F w₂ ↔ (S ctx₁+(N+1))%2^H+(N+1)<(S ctx₂+(N+1))%2^H := by
  let ctx₁ := false::pairWord w₁ B.bits
  let ctx₂ := false::pairWord w₂ B.bits
  let r := crtOuterIndexWidth ctx₁
  let N := 2^r
  let H := crtOuterPrecision ctx₁
  let S := indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1
  change F w₁ < F w₂ ↔ (S ctx₁+(N+1))%2^H+(N+1)<(S ctx₂+(N+1))%2^H
  have hr : crtOuterIndexWidth ctx₂=r := crtOuter_width_same w₂ w₁ B hlen.symm
  have hH : crtOuterPrecision ctx₂=H := crtOuter_precision_same w₂ w₁ B hlen.symm
  have hN : B<N := crtOuter_index_covers w₁ B
  have hprecision : 2*crtOddPrimeProduct B*(N+1)<2^H := by
    simpa only [H,ctx₁,N,r,crtOuterPrecision,(crtOuter_decode w₁ B).2] using
      crt_padded_precision_bound B (crtOuterIndexWidth ctx₁)
  have hinv : ∀ i : Fin N,i.val ∈ crtOddPrimeModuli B →
      ((crtOddPrimeCofactor B i.val)*crtInverseAt K u v w₁ B i.val)%i.val=1%i.val := by
    intro i hm
    have hp := crtOddPrimeModuli_mem.mp hm
    have hd := hdata w₁ B i.val hp.2.1 hp.2.2 hp.1
    simpa only [crtInverseAt,Nat.mod_mul_mod,Nat.mod_eq_of_lt hp.2.1.one_lt] using hd.2.2.1
  have hs₁ : S ctx₁=∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then
      ((F w₁%i.val)*crtInverseAt K u v w₁ B i.val)*2^H/i.val else 0 :=
    crtComputedPrecisionSum_formula K F u v hdata hzero w₁ B
  have hs₂ : S ctx₂=∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then
      ((F w₂%i.val)*crtInverseAt K u v w₁ B i.val)*2^H/i.val else 0 := by
    change indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1 (false::pairWord w₂ B.bits)=_
    rw [crtComputedPrecisionSum_formula K F u v hdata hzero w₂ B]
    change (∑ i : Fin (2^crtOuterIndexWidth ctx₂),if i.val ∈ crtOddPrimeModuli B then
      ((F w₂%i.val)*crtInverseAt K u v w₂ B i.val)*2^crtOuterPrecision ctx₂/i.val else 0)=_
    rw [hr,hH]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : i.val ∈ crtOddPrimeModuli B
    · rw [if_pos hm,if_pos hm]
      have hp := crtOddPrimeModuli_mem.mp hm
      rw [crtInverseAt_unique K F u v hdata w₂ w₁ B i.val hp.2.1 hp.2.2 hp.1]
    · rw [if_neg hm,if_neg hm]
  rw [hs₁,hs₂]
  exact padded_crt_dyadic_comparison_criterion B N H (F w₁) (F w₂) hN
    (fun i => crtInverseAt K u v w₁ B i.val) hinv hX hY hprecision

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtCompareLeftContext (B : Word → ℕ) (x : Word) : Word :=
  false::pairWord (false::false::x) (B x).bits
def crtCompareRightContext (B : Word → ℕ) (x : Word) : Word :=
  false::pairWord (false::true::x) (B x).bits
def crtComparePrecision (B : Word → ℕ) (x : Word) : ℕ := crtOuterPrecision (crtCompareLeftContext B x)
def crtCompareOffset (B : Word → ℕ) (x : Word) : ℕ := 2^crtOuterIndexWidth (crtCompareLeftContext B x)+1

lemma native_crtCompareLeftContext (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (crtCompareLeftContext B) encBits encBits := by
  have hw := bitsCons (const false) (bitsCons (const false) (id' (encIn:=encBits)))
  exact (bitsCons (const false) (bitsAppend ((bitsFrame encBits).comp hw) (natBits.comp hB))).of_enc_eq
    (fun _ => by unfold crtCompareLeftContext;rfl)
lemma native_crtCompareRightContext (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (crtCompareRightContext B) encBits encBits := by
  have hw := bitsCons (const false) (bitsCons (const true) (id' (encIn:=encBits)))
  exact (bitsCons (const false) (bitsAppend ((bitsFrame encBits).comp hw) (natBits.comp hB))).of_enc_eq
    (fun _ => by unfold crtCompareRightContext;rfl)
lemma native_crtComparePrecision (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (crtComparePrecision B) encBits encNat :=
  (native_crtOuterPrecision.comp (native_crtCompareLeftContext B hB)).of_enc_eq
    (fun _ => by unfold crtComparePrecision;rfl)
lemma native_crtCompareOffset (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (crtCompareOffset B) encBits encNat :=
  (binary_add' (binary_two_pow.comp (native_crtOuterIndexWidth.comp (native_crtCompareLeftContext B hB)))
    (const 1)).of_enc_eq (fun _ => by unfold crtCompareOffset;rfl)

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma uniform_crt_comparison_proof (C F : Word → ℕ) (j a b : ℕ)
    (hC : AtCHLevel j (NaturalGraphLanguage C))
    (hshort : ∀ q,(C q).bits.length ≤ polyBound a b q.length)
    (delta : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits)
    (hres : ∀ w p,p.Prime → C (delta (w,p))=F w%p)
    (left right : Word → Word) (B : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hleft : ∀ x,F (left x)<crtOddPrimeProduct (B x))
    (hright : ∀ x,F (right x)<crtOddPrimeProduct (B x)) :
    ∃ L : Language,AtCHLevel (j+161) L ∧
      (∀ x,L (false::x) ↔ F (left x)<F (right x)) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::false::q) k) ↔
        (C q).testBit k=true) := by
  obtain ⟨K,u,v,e,f,hKG,hK,hcopy,hzero,hfields⟩ :=
    crt_comparison_data C F j a b hC hshort delta hd hres left right hL hR
  let F₀ := pairedValueFamily F left right
  have hdata : CRTDecodedData K F₀ u v := by
    intro w B₀ p hp hp2 hpB
    have hh := hfields w B₀ p hp hp2 hpB
    exact ⟨hh.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2⟩
  let S := indexedNaturalSum (crtComputedPrecisionTerm K u v) 2 1
  have hS : AtCHLevel (j+103) (NaturalBitLanguage S) := by
    simpa only [Nat.add_assoc] using
      AtCHLevel.crt_computed_precision_sums K (j+76) e f u v hKG hK hzero
  obtain ⟨L,hLG,hcompare,hcarry⟩ :=
    uniform_dyadic_margin_comparison S (j+103) hS (crtCompareLeftContext B) (crtCompareRightContext B)
      (crtComparePrecision B) (crtCompareOffset B) (native_crtCompareLeftContext B hB)
      (native_crtCompareRightContext B hB) (native_crtComparePrecision B hB) (native_crtCompareOffset B hB)
  refine ⟨L,by simpa only [Nat.add_assoc] using hLG,?_,?_⟩
  · intro x
    have hX : F₀ (false::false::x)<crtOddPrimeProduct (B x) := by
      simpa only [F₀,pairedValueFamily_left] using hleft x
    have hY : F₀ (false::true::x)<crtOddPrimeProduct (B x) := by
      simpa only [F₀,pairedValueFamily_right] using hright x
    have hh := crt_actual_dyadic_comparison K F₀ u v hdata hzero
      (false::false::x) (false::true::x) (B x) rfl hX hY
    apply (hcompare x).trans
    simpa only [S,crtComparePrecision,crtCompareOffset,crtCompareLeftContext,crtCompareRightContext,
      F₀,pairedValueFamily_left,pairedValueFamily_right] using hh.symm
  · intro q k
    have hSkeep : S (true::true::false::q)=C q := by
      exact (crtComputedPrecisionSum_carry K u v (true::false::q)).trans (hcopy q)
    simpa only [hSkeep] using hcarry (true::true::false::q) k

end APSCounting893.Main
end Component_44

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (C F : Word → ℕ) (j a b : ℕ)
    (hC : AtCHLevel j (NaturalGraphLanguage C))
    (hshort : ∀ q,(C q).bits.length ≤ polyBound a b q.length)
    (delta : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits)
    (hres : ∀ w p,p.Prime → C (delta (w,p))=F w%p)
    (left right : Word → Word) (B : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hleft : ∀ x,F (left x)<crtOddPrimeProduct (B x))
    (hright : ∀ x,F (right x)<crtOddPrimeProduct (B x)) :
    ∃ L : Language,AtCHLevel (j+161) L ∧
      (∀ x,L (false::x) ↔ F (left x)<F (right x)) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::false::q) k) ↔
        (C q).testBit k=true) := by
  exact uniform_crt_comparison_proof C F j a b hC hshort delta hd hres left right B hL hR hB hleft hright
