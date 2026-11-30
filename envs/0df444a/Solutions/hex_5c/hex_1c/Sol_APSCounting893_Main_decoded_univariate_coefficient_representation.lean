-- Prove2me | solution 1 for APSCounting893.Main.decoded_univariate_coefficient_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:06.987135+00:00
-- url     : https://prove2.me/submissions/9eb01b25-b58e-4f61-9619-e98cd9452002

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_96.hex_e2.Thm_APSCounting893_Main_coefficient_source_bits_in_ch
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_9b.hex_f0.Thm_APSCounting893_Main_uniform_rational_formula_evaluation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma coefficientSourceValue_in_CH : AtCHLevel 984 (NaturalBitLanguage coefficientSourceValue) := coefficient_source_bits_in_ch.1
lemma decodedIntegerDenominator_bound (x : Word) : decodedIntegerDenominator x < 2^(kroneckerPackingWidth x-1) := coefficient_source_bits_in_ch.2.2.2.2.2.1 x
end APSCounting893.Main
end Component_0

section Component_1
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
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9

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
end Component_9

section Component_10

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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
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
end Component_13

section Component_14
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
end Component_14

section Component_15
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
end Component_15

section Component_16
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def variableNaturalBitBlock (F : Word → ℕ) (source : Word → Word)
    (width index : Word → ℕ) (x : Word) : ℕ :=
  (F (source x) >>> (width x*index x))%2^width x

def variableNaturalBlockBitMap (source : Word → Word) (width index : Word → ℕ)
    (q : Word × ℕ) : Option (Word × ℕ) :=
  if q.2 < width q.1 then some (source q.1,width q.1*index q.1+q.2) else none
lemma native_variableNaturalBlockBitMap (source : Word → Word) (width index : Word → ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hi : ComputableTidilyInPolyTime index encBits encNat) :
    ComputableTidilyInPolyTime (variableNaturalBlockBitMap source width index)
      (encPair encBits encNat) (encOption (encPair encBits encNat)) := by
  have hq:=id' (encIn:=encPair encBits encNat)
  have hW:=hw.comp hq.fst'
  have hI:=hi.comp hq.fst'
  have hPos:=binary_add' (binary_mul' hW hI) hq.snd'
  have hSome:=(optionSome (encPair encBits encNat)).comp ((hs.comp hq.fst').prod hPos)
  exact (ite_decide (binary_lt' hq.snd' hW) hSome (const none)).of_enc_eq (fun _=>rfl)
lemma variableNaturalBitBlock_bit (F : Word → ℕ) (source : Word → Word)
    (width index : Word → ℕ) (x : Word) (q : ℕ) :
    (variableNaturalBitBlock F source width index x).testBit q=
      (variableNaturalBlockBitMap source width index (x,q)).elim false
        (fun v=>(F v.1).testBit v.2) := by
  unfold variableNaturalBitBlock variableNaturalBlockBitMap
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : q < width x <;> simp only [h,decide_true,decide_false,
    Bool.true_and,Bool.false_and,if_true,if_false,Option.elim_some,Option.elim_none]
lemma AtCHLevel.variable_natural_bit_block {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (source : Word → Word) (width index : Word → ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hi : ComputableTidilyInPolyTime index encBits encNat) :
    AtCHLevel (j+2) (NaturalBitLanguage (variableNaturalBitBlock F source width index)) :=
  hF.natural_bit_map (variableNaturalBlockBitMap source width index)
    (native_variableNaturalBlockBitMap source width index hs hw hi)
    (variableNaturalBitBlock_bit F source width index)
lemma variableNaturalBitBlock_exponential_height (F : Word → ℕ) (source : Word → Word)
    (width index : Word → ℕ) (hw : ComputableTidilyInPolyTime width encBits encNat) :
    ∃ c d : ℕ,∀ x,(variableNaturalBitBlock F source width index x).bits.length ≤ 2^polyBound c d x.length := by
  obtain ⟨c,d,hsize⟩:=hw.polyBounded_length.exists_le
  have hwidth : ∀ x,(width x).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hsize
  refine ⟨c,d,?_⟩
  intro x
  have hh : (variableNaturalBitBlock F source width index x).bits.length ≤ width x := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    exact Nat.mod_lt _ (by positivity)
  have hb : width x < 2^polyBound c d x.length :=
    Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hwidth x)
  exact hh.trans hb.le
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma native_kroneckerPackingRadix : ComputableTidilyInPolyTime kroneckerPackingRadix encBits encNat := coefficient_source_bits_in_ch.2.1
lemma native_kroneckerPackingWidth : ComputableTidilyInPolyTime kroneckerPackingWidth encBits encNat := coefficient_source_bits_in_ch.2.2.1
lemma native_kroneckerPackingCount : ComputableTidilyInPolyTime kroneckerPackingCount encBits encNat := coefficient_source_bits_in_ch.2.2.2.1
end APSCounting893.Main
end Component_17

section Component_18
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def decodedCoefficientDigit (z : Word) : ℕ :=
  variableNaturalBitBlock decodedPackedInteger Turing.MultiTapeTM.unframe
    (fun z=>kroneckerPackingWidth (Turing.MultiTapeTM.unframe z))
    (fun z=>ofBits (Turing.MultiTapeTM.dropFrame z)) z
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma decodedPackedPolynomial_degree_bound (x : Word) : (decodedPackedPolynomial x).natDegree < kroneckerPackingCount x := coefficient_source_bits_in_ch.2.2.2.2.1 x
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma decodedPackedInteger_coefficient_block (x : Word) (q : ℕ) (hq : q < kroneckerPackingCount x) :
    (((decodedPackedInteger x/2^(kroneckerPackingWidth x*q))%2^kroneckerPackingWidth x : ℕ) : ℤ)-
      (2^(kroneckerPackingWidth x-1) : ℤ)=(decodedPackedPolynomial x).coeff q := coefficient_source_bits_in_ch.2.2.2.2.2.2 x q hq
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def coefficientReaderNatural (w : Word) : ℕ :=
  let x:=unframe w
  let a:=unframe x
  let q:=ofBits (dropFrame x)
  let label:=dropFrame w
  if label.headD false then decodedIntegerDenominator a
  else if label.tail.headD false ∨ ¬q < kroneckerPackingCount a then 2^(kroneckerPackingWidth a-1)
  else decodedCoefficientDigit x

def coefficientReaderBitMap (u : Word × ℕ) : Option (Word × ℕ) :=
  let x:=unframe u.1
  let a:=unframe x
  let q:=ofBits (dropFrame x)
  let label:=dropFrame u.1
  if label.headD false then some ([true,false]++a,u.2)
  else if label.tail.headD false ∨ ¬q < kroneckerPackingCount a then some ([true,true]++a,u.2)
  else if u.2 < kroneckerPackingWidth a then
    some (false::a,kroneckerPackingWidth a*q+u.2)
  else none
lemma native_coefficientReaderBitMap : ComputableTidilyInPolyTime coefficientReaderBitMap
    (encPair encBits encNat) (encOption (encPair encBits encNat)) := by
  have hi:=id' (encIn:=encPair encBits encNat)
  have hx:=ComputableTidilyInPolyTime.unframe.comp hi.fst'
  have ha:=ComputableTidilyInPolyTime.unframe.comp hx
  have hq:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)
  have hLabel:=ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  have hW:=native_kroneckerPackingWidth.comp ha
  have hN:=native_kroneckerPackingCount.comp ha
  have hD:=(optionSome (encPair encBits encNat)).comp
    ((bitsAppend (const [true,false]) ha).prod hi.snd')
  have hH:=(optionSome (encPair encBits encNat)).comp
    ((bitsAppend (const [true,true]) ha).prod hi.snd')
  have hPos:=binary_add' (binary_mul' hW hq) hi.snd'
  have hP:=(optionSome (encPair encBits encNat)).comp ((bitsCons (const false) ha).prod hPos)
  have hB:=ite_decide (binary_lt' hi.snd' hW) hP (const none)
  have hOff:=bool_or.comp ((hHead.comp (bitsTail.comp hLabel)).prod (bool_not.comp (binary_lt' hq hN)))
  have hh:=(hHead.comp hLabel).cond hD (hOff.cond hH hB)
  apply hh.of_enc_eq
  intro u
  congr 1
  by_cases hN : ofBits (dropFrame (unframe u.1)) < kroneckerPackingCount (unframe (unframe u.1)) <;>
    simp [coefficientReaderBitMap,Function.comp_apply,hN]
lemma coefficientReaderBitMap_correct (w : Word) (k : ℕ) :
    (coefficientReaderNatural w).testBit k=
      (coefficientReaderBitMap (w,k)).elim false (fun v=>(coefficientSourceValue v.1).testBit v.2) := by
  unfold coefficientReaderNatural coefficientReaderBitMap
  dsimp only
  split_ifs with hD hH hB
  · simp [coefficientSourceValue]
  · simp [coefficientSourceValue]
  · simp only [Option.elim_some]
    rw [show coefficientSourceValue (false::unframe (unframe w))=
      decodedPackedInteger (unframe (unframe w)) by rfl]
    unfold decodedCoefficientDigit variableNaturalBitBlock
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [hB]
  · unfold decodedCoefficientDigit variableNaturalBitBlock
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [hB]
lemma coefficientReaderNatural_in_CH : AtCHLevel 986 (NaturalBitLanguage coefficientReaderNatural) :=
  coefficientSourceValue_in_CH.natural_bit_map coefficientReaderBitMap native_coefficientReaderBitMap
    coefficientReaderBitMap_correct
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma coefficientReaderNatural_bits_bound (x i : Word) :
    (coefficientReaderNatural (frame x++i)).bits.length ≤ kroneckerPackingWidth (unframe x) := by
  have hW : 0 < kroneckerPackingWidth (unframe x) := by unfold kroneckerPackingWidth;omega
  unfold coefficientReaderNatural
  simp only [unframe_frame_append,dropFrame_frame_append]
  split_ifs
  · have hh:=decodedIntegerDenominator_bound (unframe x)
    have hs:=Nat.size_le.mpr hh
    have hb:(decodedIntegerDenominator (unframe x)).bits.length ≤ kroneckerPackingWidth (unframe x)-1 := by
      simpa only [Nat.size_eq_bits_len] using hs
    omega
  · have hh : 2^(kroneckerPackingWidth (unframe x)-1) < 2^kroneckerPackingWidth (unframe x) :=
      Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hW (by decide))
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hh
  · unfold decodedCoefficientDigit variableNaturalBitBlock
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    exact Nat.mod_lt _ (by positivity)
lemma coefficientReaderNatural_exponential_height :
    ∃ c d : ℕ,∀ x i : Word,
      (coefficientReaderNatural (frame x++i)).bits.length ≤ 2^polyBound c d x.length := by
  obtain ⟨c,d,hsize⟩:=(native_kroneckerPackingWidth.comp ComputableTidilyInPolyTime.unframe).polyBounded_length.exists_le
  have hW : ∀ x,(kroneckerPackingWidth (unframe x)).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound,Function.comp_apply] using hsize
  refine ⟨c,d,?_⟩
  intro x i
  exact (coefficientReaderNatural_bits_bound x i).trans
    (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hW x)).le
end APSCounting893.Main
end Component_22

section Component_23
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
end Component_23

section Component_24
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
end Component_24

section Component_25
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
end Component_25

section Component_26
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
end Component_26

section Component_27
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open ConstantFreeRationalFormula
lemma native_fixedFormulaDescriptor (f : ConstantFreeRationalFormula Word) :
    ComputableTidilyInPolyTime (fun path : List ℕ=>descriptor (f.atPath path))
      (encList encNat) encFormulaDescriptor := by
  induction f with
  | input i=>
    have hh:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).cond
      (const (encMid:=encFormulaDescriptor) (1,(0,i))) (const (encMid:=encFormulaDescriptor) (0,(0,[])))
    apply hh.of_enc_eq
    intro path
    cases path <;> rfl
  | one=>
    have hh:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).cond
      (const (encMid:=encFormulaDescriptor) (2,(0,[]))) (const (encMid:=encFormulaDescriptor) (0,(0,[])))
    apply hh.of_enc_eq
    intro path
    cases path <;> rfl
  | neg f ih=>
    have hh:=native_fixedDescriptorDispatch 1 (3,(1,[]))
      (fun _ path=>descriptor (f.atPath path)) (fun _=>ih)
    apply hh.of_enc_eq
    intro path
    cases path with
    | nil=>rfl
    | cons j js=>
      by_cases hj : j=0
      · subst j;simp [fixedDescriptorDispatch,atPath,child,descriptor]
      · have hlt : ¬j < 1 := by omega
        simp [fixedDescriptorDispatch,atPath,child,descriptor,hj,hlt]
  | inv f ih=>
    have hh:=native_fixedDescriptorDispatch 1 (4,(1,[]))
      (fun _ path=>descriptor (f.atPath path)) (fun _=>ih)
    apply hh.of_enc_eq
    intro path
    cases path with
    | nil=>rfl
    | cons j js=>
      by_cases hj : j=0
      · subst j;simp [fixedDescriptorDispatch,atPath,child,descriptor]
      · have hlt : ¬j < 1 := by omega
        simp [fixedDescriptorDispatch,atPath,child,descriptor,hj,hlt]
  | sum m fs ih=>
    have hh:=native_fixedDescriptorDispatch m (5,(m,[]))
      (fun i path=>descriptor ((fs i).atPath path)) ih
    apply hh.of_enc_eq
    intro path
    cases path with
    | nil=>rfl
    | cons j js=>
      by_cases hj : j < m <;> simp [fixedDescriptorDispatch,atPath,child,descriptor,List.getElem?_ofFn,hj]
  | prod m fs ih=>
    have hh:=native_fixedDescriptorDispatch m (6,(m,[]))
      (fun i path=>descriptor ((fs i).atPath path)) ih
    apply hh.of_enc_eq
    intro path
    cases path with
    | nil=>rfl
    | cons j js=>
      by_cases hj : j < m <;> simp [fixedDescriptorDispatch,atPath,child,descriptor,List.getElem?_ofFn,hj]
lemma uniform_fixed_rational_formula (f : ConstantFreeRationalFormula Word) :
    UniformRationalFormulaFamily (fun _=>f) := by
  refine ⟨fun q=>descriptor (f.atPath q.2),?_,fun _ _=>rfl⟩
  exact ((native_fixedFormulaDescriptor f).comp (snd encBits (encList encNat))).computableInPolyTime
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
open ConstantFreeRationalFormula
/-- Read an offset digit, its positive offset, and the cleared denominator. -/
def coefficientQuotientFormula : ConstantFreeRationalFormula Word :=
  .prod 2 (fun i=>if i.val=0 then
    .sum 2 (fun j=>if j.val=0 then .input [false,false] else .neg (.input [false,true]))
    else .inv (.input [true]))
lemma coefficientQuotientFormula_value (v : Word → ℚ) :
    coefficientQuotientFormula.eval v=(v [false,false]-v [false,true])/v [true] := by
  simp [coefficientQuotientFormula,ConstantFreeRationalFormula.eval,Fin.sum_univ_two,
    Fin.prod_univ_two,sub_eq_add_neg,div_eq_mul_inv]
lemma coefficientQuotientFormula_depth : coefficientQuotientFormula.depth ≤ 4 := by
  simp [coefficientQuotientFormula,ConstantFreeRationalFormula.depth,Finset.univ_fin2]
lemma coefficientQuotientFormula_uniform :
    UniformRationalFormulaFamily (fun _=>coefficientQuotientFormula) :=
  uniform_fixed_rational_formula _
end APSCounting893.Main
end Component_28

section Component_29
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
end Component_29

section Component_30

end Component_30

section Component_31

end Component_31

section Component_32

end Component_32

section Component_33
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
end Component_33

section Component_34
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
end Component_34

section Component_35
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalInputRoot (z : Word) : Word := unframe z
def rationalInputAddress (z : Word) : Word := unframe (dropFrame z)
def rationalInputPart (z : Word) : ℕ := rationalOutputPart (dropFrame z)
def rationalInputIndex (z : Word) : ℕ := rationalOutputIndex (dropFrame z)
def rationalInputCode (x i : Word) (t q : ℕ) : Word := frame x++rationalOutputCode i t q
def rationalInputValid (z : Word) : Bool :=
  decide (z=rationalInputCode (rationalInputRoot z) (rationalInputAddress z)
    (rationalInputPart z) (rationalInputIndex z))
lemma native_rationalInputRoot : ComputableTidilyInPolyTime rationalInputRoot encBits encBits :=
  ComputableTidilyInPolyTime.unframe
lemma native_rationalInputAddress : ComputableTidilyInPolyTime rationalInputAddress encBits encBits :=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.dropFrame
lemma native_rationalInputPart : ComputableTidilyInPolyTime rationalInputPart encBits encNat :=
  native_rationalOutputPart.comp ComputableTidilyInPolyTime.dropFrame
lemma native_rationalInputIndex : ComputableTidilyInPolyTime rationalInputIndex encBits encNat :=
  native_rationalOutputIndex.comp ComputableTidilyInPolyTime.dropFrame
lemma native_rationalInputCode : ComputableTidilyInPolyTime
    (fun q : Word × (Word × (ℕ × ℕ))=>rationalInputCode q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encBits (encPair encBits (encPair encNat encNat))) encBits := by
  have hi:=id' (encIn:=encPair encBits (encPair encBits (encPair encNat encNat)))
  exact bitsAppend ((bitsFrame encBits).comp hi.fst') (native_rationalOutputCode.comp hi.snd')
lemma native_rationalInputValid : ComputableTidilyInPolyTime rationalInputValid encBits encBool :=
  decide_eq' (id' (encIn:=encBits)) (native_rationalInputCode.comp
    (native_rationalInputRoot.prod (native_rationalInputAddress.prod
      (native_rationalInputPart.prod native_rationalInputIndex))))
lemma rationalInput_parse_code (x i : Word) (p : CoefficientPart) (q : ℕ) :
    rationalInputRoot (rationalInputBitQuery x i p q)=x ∧
    rationalInputAddress (rationalInputBitQuery x i p q)=i ∧
    rationalInputPart (rationalInputBitQuery x i p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    rationalInputIndex (rationalInputBitQuery x i p q)=q ∧
    rationalInputValid (rationalInputBitQuery x i p q)=true := by
  have he:rationalInputBitQuery x i p q=frame x++rationalOutputBitQuery i p q := by
    simp only [rationalInputBitQuery,rationalOutputBitQuery,List.append_assoc]
  have hh:=rationalOutput_parse_code i p q
  rw [he]
  simp only [rationalInputRoot,rationalInputAddress,rationalInputPart,rationalInputIndex,
    unframe_frame_append,dropFrame_frame_append]
  refine ⟨trivial,hh.1,hh.2.1,hh.2.2.1,?_⟩
  unfold rationalInputValid rationalInputCode rationalInputRoot rationalInputAddress rationalInputPart rationalInputIndex
  simp only [unframe_frame_append,dropFrame_frame_append,hh.1,hh.2.1,hh.2.2.1]
  cases p <;> simp [rationalOutputBitQuery,rationalOutputCode,rationalOutputPartCode,
    CoefficientPart.encode,List.append_assoc]
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def positiveRationalInputs (F : Word → ℕ) (x i : Word) : RationalPair :=
  ((F (frame x++i) : ℤ),1)
def positiveRationalInputQuery (z : Word) : Word :=
  if rationalInputValid z then
    if rationalInputPart z=1 then
      [false,false]++naturalBitQuery (frame (rationalInputRoot z)++rationalInputAddress z) (rationalInputIndex z)
    else if rationalInputPart z=2 then
      if rationalInputIndex z=0 then [true,true] else [true,false]
    else [true,false]
  else [true,false]
lemma native_positiveRationalInputQuery : ComputableTidilyInPolyTime positiveRationalInputQuery encBits encBits := by
  have hsource:=bitsAppend ((bitsFrame encBits).comp native_rationalInputRoot) native_rationalInputAddress
  have hq:=bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hsource)
    (native_graph_encodeNat.comp native_rationalInputIndex))
  have hDen:=ite_decide (decide_eq' native_rationalInputIndex (const 0))
    (const (encMid:=encBits) [true,true]) (const (encMid:=encBits) [true,false])
  have hRest:=ite_decide (decide_eq' native_rationalInputPart (const 2)) hDen (const (encMid:=encBits) [true,false])
  have hh:=native_rationalInputValid.cond
    (ite_decide (decide_eq' native_rationalInputPart (const 1)) hq hRest) (const (encMid:=encBits) [true,false])
  exact hh.of_enc_eq (fun _=>rfl)
lemma positiveRationalInputQuery_correct (F : Word → ℕ) (z : Word) :
    taggedOracle (NaturalBitLanguage F) (positiveRationalInputQuery z) ↔
      RationalInputBitLanguage (positiveRationalInputs F) z := by
  by_cases hv : rationalInputValid z=true
  · have hz : z=rationalInputCode (rationalInputRoot z) (rationalInputAddress z)
        (rationalInputPart z) (rationalInputIndex z) := of_decide_eq_true hv
    have hLe : rationalInputPart z ≤ 2 := rationalOutputPart_le (dropFrame z)
    have hCases : rationalInputPart z=0 ∨ rationalInputPart z=1 ∨ rationalInputPart z=2 := by omega
    rcases hCases with hp|hp|hp
    · have he : z=rationalInputBitQuery (rationalInputRoot z) (rationalInputAddress z)
          .sign (rationalInputIndex z) := by simpa [hp,rationalInputCode,rationalOutputCode,
            rationalInputBitQuery,rationalOutputPartCode,CoefficientPart.encode,ite_true,List.append_assoc] using hz
      conv_rhs=>rw [he,rationalInputBitLanguage_query_iff]
      simp [positiveRationalInputQuery,hv,hp,taggedOracle,positiveRationalInputs,representationBit]
    · have he : z=rationalInputBitQuery (rationalInputRoot z) (rationalInputAddress z)
          .numerator (rationalInputIndex z) := by simpa [hp,rationalInputCode,rationalOutputCode,
            rationalInputBitQuery,rationalOutputPartCode,CoefficientPart.encode,ite_true,ite_false,List.append_assoc] using hz
      conv_rhs=>rw [he,rationalInputBitLanguage_query_iff]
      simp [positiveRationalInputQuery,hv,hp,taggedOracle,naturalBitQuery_correct,
        positiveRationalInputs,representationBit]
    · have he : z=rationalInputBitQuery (rationalInputRoot z) (rationalInputAddress z)
          .denominator (rationalInputIndex z) := by simpa [hp,rationalInputCode,rationalOutputCode,
            rationalInputBitQuery,rationalOutputPartCode,CoefficientPart.encode,ite_true,ite_false,List.append_assoc] using hz
      conv_rhs=>rw [he,rationalInputBitLanguage_query_iff]
      by_cases hq : rationalInputIndex z=0 <;>
        simp [positiveRationalInputQuery,hv,hp,hq,taggedOracle,positiveRationalInputs,representationBit]
      exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hq)
  · simp [positiveRationalInputQuery,hv,taggedOracle]
    rintro ⟨x,i,p,q,he,hbit⟩
    subst z
    exact hv (rationalInput_parse_code x i p q).2.2.2.2
lemma AtCHLevel.positive_rational_inputs {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) :
    AtCHLevel (j+2) (RationalInputBitLanguage (positiveRationalInputs F)) := by
  have hh:=hF.native_tagged_preimage positiveRationalInputQuery native_positiveRationalInputQuery.computableInPolyTime
  have he : (fun z=>taggedOracle (NaturalBitLanguage F) (positiveRationalInputQuery z))=
      RationalInputBitLanguage (positiveRationalInputs F) := by
    funext z
    exact propext (positiveRationalInputQuery_correct F z)
  rwa [he] at hh
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma positiveRationalInputs_value (F : Word → ℕ) (x i : Word) :
    (positiveRationalInputs F x i).value=(F (frame x++i) : ℚ) := by
  simp [positiveRationalInputs,RationalPair.value]
lemma coefficientReader_digit (x : Word) :
    coefficientReaderNatural (frame x++[false,false])=
      if ofBits (dropFrame x) < kroneckerPackingCount (unframe x)
      then decodedCoefficientDigit x else 2^(kroneckerPackingWidth (unframe x)-1) := by
  by_cases hq : ofBits (dropFrame x) < kroneckerPackingCount (unframe x) <;>
    simp [coefficientReaderNatural,unframe_frame_append,dropFrame_frame_append,hq]
lemma coefficientReader_offset (x : Word) :
    coefficientReaderNatural (frame x++[false,true])=2^(kroneckerPackingWidth (unframe x)-1) := by
  simp [coefficientReaderNatural,unframe_frame_append,dropFrame_frame_append]
lemma coefficientReader_denominator (x : Word) :
    coefficientReaderNatural (frame x++[true])=decodedIntegerDenominator (unframe x) := by
  simp [coefficientReaderNatural,unframe_frame_append,dropFrame_frame_append]
lemma coefficientReader_formula_value (x : Word) :
    coefficientQuotientFormula.eval (fun i=>(positiveRationalInputs coefficientReaderNatural x i).value)=
      (((decodedPackedPolynomial (unframe x)).coeff (ofBits (dropFrame x)) : ℤ) : ℚ)/
        (decodedIntegerDenominator (unframe x) : ℚ) := by
  rw [coefficientQuotientFormula_value]
  simp only [positiveRationalInputs_value,coefficientReader_digit,coefficientReader_offset,
    coefficientReader_denominator]
  by_cases hq : ofBits (dropFrame x) < kroneckerPackingCount (unframe x)
  · rw [if_pos hq]
    have hDigit : decodedCoefficientDigit x=
        decodedPackedInteger (unframe x)/
          2^(kroneckerPackingWidth (unframe x)*ofBits (dropFrame x))%
            2^kroneckerPackingWidth (unframe x) := by
      unfold decodedCoefficientDigit variableNaturalBitBlock
      rw [Nat.shiftRight_eq_div_pow]
    have hh:=decodedPackedInteger_coefficient_block (unframe x) (ofBits (dropFrame x)) hq
    have hc:=congrArg (fun z : ℤ=>(z : ℚ)) hh
    rw [hDigit]
    apply congrArg (fun z : ℚ=>z/(decodedIntegerDenominator (unframe x) : ℚ))
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] using hc
  · rw [if_neg hq]
    have hh:(decodedPackedPolynomial (unframe x)).coeff (ofBits (dropFrame x))=0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((decodedPackedPolynomial_degree_bound (unframe x)).trans_le (Nat.le_of_not_gt hq))
    simp [hh]
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma decodedCoefficientRationalRepresentation_proof :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 18761 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,(rho x).value=
        (((decodedPackedPolynomial (unframe x)).coeff (ofBits (dropFrame x)) : ℤ) : ℚ)/
          (decodedIntegerDenominator (unframe x) : ℚ)) := by
  obtain ⟨c,d,hInputHeight⟩:=coefficientReaderNatural_exponential_height
  let v:=positiveRationalInputs coefficientReaderNatural
  have hBits : AtCHLevel 988 (RationalInputBitLanguage v) :=
    coefficientReaderNatural_in_CH.positive_rational_inputs
  have hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length := by
    intro x i
    simpa only [v,positiveRationalInputs,Int.natAbs_natCast] using hInputHeight x i
  have hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length := by
    intro x i
    have hh : 1 ≤ 2^polyBound c d x.length := Nat.one_le_pow _ _ (by decide)
    simpa [v,positiveRationalInputs] using hh
  have hPositive : ∀ x i,0 < (v x i).2 := by intro x i;exact Nat.zero_lt_one
  obtain ⟨rho,C,E,hOut,hDen,hHeight,hValue⟩:=uniform_rational_formula_evaluation
    (fun _=>coefficientQuotientFormula) v 4 988 c d coefficientQuotientFormula_uniform
    (fun _=>coefficientQuotientFormula_depth) hBits hNum hDenHeight hPositive
  refine ⟨rho,C,E,hOut,hDen,hHeight,?_⟩
  intro x
  rw [hValue]
  exact coefficientReader_formula_value x
end APSCounting893.Main
end Component_38

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 18761 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,(rho x).value=
        (((decodedPackedPolynomial (unframe x)).coeff (ofBits (dropFrame x)) : ℤ) : ℚ)/
          (decodedIntegerDenominator (unframe x) : ℚ)) := by
  exact decodedCoefficientRationalRepresentation_proof
