-- Prove2me | solution 1 for APSCounting893.Main.linear_factor_coefficients_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T22:01:08.000355+00:00
-- url     : https://prove2.me/submissions/d97a15a3-4078-474b-951d-58f02e0f0ac7

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_a6.hex_21.Thm_APSCounting893_Main_native_polynomial_simulation
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_12.hex_b8.Thm_APSCounting893_Main_uniform_implicit_gate_product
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
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def linearFactorPackingWidth (N A : Word → ℕ) (x : Word) : ℕ :=
  (N x+1)*((A x+1).bits.length+1)+1
lemma native_linearFactorPackingWidth (N A : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat) :
    ComputableTidilyInPolyTime (linearFactorPackingWidth N A) encBits encNat := by
  have hL:=unary_to_binary.comp ((encoding_length encNat).comp (binary_add' hA (const 1)))
  exact (binary_add' (binary_mul' (binary_add' hN (const 1)) (binary_add' hL (const 1))) (const 1)).of_enc_eq
    (fun _=>by simp only [linearFactorPackingWidth,Function.comp_apply,encNat_apply])
def boundedLinearFactorPoint (a : Word × ℕ → ℕ) (A : Word → ℕ) (z : Word) : ℕ :=
  min (a (unframe z,ofBits (dropFrame z))) (A (unframe z))
lemma native_boundedLinearFactorPoint (a : Word × ℕ → ℕ) (A : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat) :
    ComputableTidilyInPolyTime (boundedLinearFactorPoint a A) encBits encNat := by
  have hx:=ComputableTidilyInPolyTime.unframe
  have hi:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hv:=ha.comp (hx.prod hi)
  have hB:=hA.comp hx
  exact (ite_decide (binary_le' hv hB) hv hB).of_enc_eq (fun z=>by
    simp only [boundedLinearFactorPoint,Function.comp_apply,min_def])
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def naturalBitMembershipTest (bit : Word × ℕ → Bool) (z : Word) : Bool :=
  (parseNaturalBitQuery z).elim false bit
lemma native_naturalBitMembershipTest (bit : Word × ℕ → Bool)
    (hBit : ComputableTidilyInPolyTime bit (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (naturalBitMembershipTest bit) encBits encBool := by
  exact (optionElimWithInput (body:=fun (_ : Word) (q : Word × ℕ)=>bit q)
    native_parseNaturalBitQuery (const false) (hBit.comp (snd encBits (encPair encBits encNat)))).of_enc_eq
    (fun _=>rfl)
lemma naturalBitMembershipTest_correct (F : Word → ℕ) (bit : Word × ℕ → Bool)
    (hBit : ∀ x q,bit (x,q)=(F x).testBit q) (z : Word) :
    naturalBitMembershipTest bit z=true ↔ NaturalBitLanguage F z := by
  unfold naturalBitMembershipTest
  cases hp : parseNaturalBitQuery z with
  | none=>
    simp only [Option.elim_none,Bool.false_eq_true,false_iff]
    rintro ⟨x,q,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some v=>
    simp only [Option.elim_some,hBit]
    rw [parseNaturalBitQuery_inverse z v.1 v.2 hp,naturalBitQuery_correct]
lemma native_natural_bits_level_zero (F : Word → ℕ) (bit : Word × ℕ → Bool)
    (hNative : ComputableTidilyInPolyTime bit (encPair encBits encNat) encBool)
    (hBit : ∀ x q,bit (x,q)=(F x).testBit q) :
    AtCHLevel 0 (NaturalBitLanguage F) := by
  have hh:=native_polynomial_simulation.2 (naturalBitMembershipTest bit)
    (native_naturalBitMembershipTest bit hNative).computableInPolyTime (fun _=>False)
  have he : (fun z=>naturalBitMembershipTest bit z=true)=NaturalBitLanguage F := by
    funext z
    exact propext (naturalBitMembershipTest_correct F bit hBit z)
  rw [he] at hh
  exact hh
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma powerOfTwo_bounded_add_testBit (w a q : ℕ) (ha : a < 2^w) :
    (2^w+a).testBit q=if q < w then a.testBit q else decide (q=w) := by
  have hh:=Nat.testBit_two_pow_mul_add 1 ha q
  simp only [mul_one] at hh
  rw [hh]
  by_cases hq : q < w
  · rw [if_pos hq,if_pos hq]
  · rw [if_neg hq,if_neg hq]
    have he : q-w=0 ↔ q=w := by omega
    apply Bool.eq_iff_iff.mpr
    simpa only [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq] using he
def nativePowerOfTwoBoundedAdditionBit (width value : Word → ℕ) (q : Word × ℕ) : Bool :=
  if q.2 < width q.1 then (value q.1).testBit q.2 else decide (q.2=width q.1)
lemma native_powerOfTwoBoundedAdditionBit (width value : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hv : ComputableTidilyInPolyTime value encBits encNat) :
    ComputableTidilyInPolyTime (nativePowerOfTwoBoundedAdditionBit width value) (encPair encBits encNat) encBool := by
  have hx:=fst encBits encNat
  have hq:=snd encBits encNat
  exact (ite_decide (binary_lt' hq (hw.comp hx)) (native_binary_bit_read.comp ((hv.comp hx).prod hq))
    (decide_eq' hq (hw.comp hx))).of_enc_eq (fun _=>rfl)
lemma powerOfTwo_bounded_add_bits_level_zero (width value : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hv : ComputableTidilyInPolyTime value encBits encNat)
    (hBound : ∀ x,value x < 2^width x) :
    AtCHLevel 0 (NaturalBitLanguage (fun x=>2^width x+value x)) := by
  apply native_natural_bits_level_zero _ (nativePowerOfTwoBoundedAdditionBit width value)
    (native_powerOfTwoBoundedAdditionBit width value hw hv)
  intro x q
  exact (powerOfTwo_bounded_add_testBit (width x) (value x) q (hBound x)).symm
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma powerOfTwo_bounded_add_exponential_height (width value : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hBound : ∀ x,value x < 2^width x) :
    ∃ c d : ℕ,∀ x,(2^width x+value x).bits.length ≤ 2^polyBound c d x.length := by
  obtain ⟨c,d,hLen⟩:=(binary_add' hw (const 1)).polyBounded_length.exists_le
  have hh : ∀ x,(width x+1).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hLen
  refine ⟨c,d,?_⟩
  intro x
  have hW : width x+1 < 2^polyBound c d x.length :=
    Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hh x)
  have hF : 2^width x+value x < 2^(width x+1) := by
    have hv:=hBound x
    rw [pow_succ]
    omega
  have hBits : (2^width x+value x).bits.length ≤ width x+1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hF
  exact hBits.trans hW.le
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma linearFactorPackingWidth_point_bound (N A : Word → ℕ) (x : Word) :
    A x < 2^linearFactorPackingWidth N A x := by
  have hh : A x+1 < 2^(A x+1).bits.length:=Nat.size_le.mp (by rw [Nat.size_eq_bits_len])
  have hw : (A x+1).bits.length ≤ linearFactorPackingWidth N A x := by
    unfold linearFactorPackingWidth
    nlinarith
  exact (Nat.lt_succ_self (A x)).trans_le (hh.le.trans (Nat.pow_le_pow_right (by decide) hw))
def linearFactorPackingInput (N A : Word → ℕ) (a : Word × ℕ → ℕ) (z : Word) : ℕ :=
  2^linearFactorPackingWidth N A (unframe z)+boundedLinearFactorPoint a A z
lemma linearFactorPackingInput_bound (N A : Word → ℕ) (a : Word × ℕ → ℕ) (z : Word) :
    boundedLinearFactorPoint a A z < 2^linearFactorPackingWidth N A (unframe z) :=
  (min_le_right _ _).trans_lt (linearFactorPackingWidth_point_bound N A (unframe z))
lemma linearFactorPackingInput_bits (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat) :
    AtCHLevel 0 (NaturalBitLanguage (linearFactorPackingInput N A a)) := by
  exact powerOfTwo_bounded_add_bits_level_zero
    (fun z=>linearFactorPackingWidth N A (unframe z)) (boundedLinearFactorPoint a A)
    ((native_linearFactorPackingWidth N A hN hA).comp ComputableTidilyInPolyTime.unframe)
    (native_boundedLinearFactorPoint a A ha hA) (linearFactorPackingInput_bound N A a)
lemma linearFactorPackingInput_height (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat) :
    ∃ c d : ℕ,∀ z,(linearFactorPackingInput N A a z).bits.length ≤ 2^polyBound c d z.length := by
  exact powerOfTwo_bounded_add_exponential_height
    (fun z=>linearFactorPackingWidth N A (unframe z)) (boundedLinearFactorPoint a A)
    ((native_linearFactorPackingWidth N A hN hA).comp ComputableTidilyInPolyTime.unframe)
    (linearFactorPackingInput_bound N A a)
end APSCounting893.Main
end Component_13

section Component_14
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
end Component_14

section Component_15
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
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma naturalPolynomial_coeff_le_eval_one (p : Polynomial ℕ) (q : ℕ) : p.coeff q ≤ p.eval 1 := by
  classical
  by_cases hq : q < p.natDegree+1
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (fun i hi=>Nat.zero_le _) (Finset.mem_range.mpr hq)
  · have hz : p.coeff q=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz]
    exact Nat.zero_le _
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma naturalLinearFactors_coefficient_bound {N : ℕ} (a : Fin N → ℕ) (A : ℕ) (hA : ∀ i,a i ≤ A) (q : ℕ) :
    (∏ i : Fin N,(Polynomial.X+Polynomial.C (a i))).coeff q ≤ (A+1)^N := by
  apply (naturalPolynomial_coeff_le_eval_one _ q).trans
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  have hh:=Finset.prod_le_prod' (s:=Finset.univ) (fun i hi=>Nat.add_le_add_left (hA i) 1)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.add_comm] using hh
lemma naturalLinearFactors_packing_width_bound (N A : ℕ) :
    (A+1)^N < 2^((N+1)*((A+1).bits.length+1)+1) := by
  have ha : A+1 < 2^(A+1).bits.length :=
    Nat.size_le.mp (by rw [Nat.size_eq_bits_len])
  have hh:=Nat.pow_le_pow_left ha.le N
  rw [←pow_mul] at hh
  have hw : (A+1).bits.length*N < (N+1)*((A+1).bits.length+1)+1 := by nlinarith
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) hw)
lemma naturalLinearFactors_coeff_packing {N : ℕ} (a : Fin N → ℕ) (A : ℕ) (hA : ∀ i,a i ≤ A) (q : ℕ) :
    let w:=(N+1)*((A+1).bits.length+1)+1
    (∏ i : Fin N,(2^w+a i))/2^(w*q)%2^w=
      (∏ i : Fin N,(Polynomial.X+Polynomial.C (a i))).coeff q := by
  dsimp only
  let w:=(N+1)*((A+1).bits.length+1)+1
  have hCoeff : ∀ i,(∏ j : Fin N,(Polynomial.X+Polynomial.C (a j))).coeff i < 2^w :=
    fun i=>(naturalLinearFactors_coefficient_bound a A hA i).trans_lt (naturalLinearFactors_packing_width_bound N A)
  have hh:=naturalPolynomial_coeff_block (∏ j : Fin N,(Polynomial.X+Polynomial.C (a j))) (2^w) (by positivity) hCoeff q
  rw [Polynomial.eval_prod] at hh
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,←pow_mul] at hh
  exact hh
end APSCounting893.Main
end Component_17

section Component_18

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
end Component_18

section Component_19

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
end Component_19

section Component_20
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
end Component_20

section Component_21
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
end Component_21

section Component_22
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
end Component_22

section Component_23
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
end Component_23

section Component_24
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
end Component_24

section Component_25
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
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_root_width_exponential_height (width : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat) (F : Word → ℕ)
    (hBound : ∀ z,F z < 2^width (unframe z)) :
    ∃ c d : ℕ,∀ z,(F z).bits.length ≤ 2^polyBound c d (unframe z).length := by
  obtain ⟨c,d,hLen⟩:=hw.polyBounded_length.exists_le
  have hW : ∀ x,(width x).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hLen
  refine ⟨c,d,?_⟩
  intro z
  have hBits : (F z).bits.length ≤ width (unframe z) := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hBound z)
  exact hBits.trans (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hW (unframe z))).le
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def linearFactorPackingChild (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_linearFactorPackingChild :
    ComputableTidilyInPolyTime linearFactorPackingChild (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
lemma linearFactorPackingInput_child (N A : Word → ℕ) (a : Word × ℕ → ℕ) (x : Word) (i : ℕ) :
    linearFactorPackingInput N A a (linearFactorPackingChild (x,i))=
      2^linearFactorPackingWidth N A x+min (a (x,i)) (A x) := by
  simp only [linearFactorPackingInput,linearFactorPackingChild,boundedLinearFactorPoint,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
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
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def carriedVariableBlockBitMap (carry source : Word → Word) (width index : Word → ℕ)
    (q : Word × ℕ) : Option (Word × ℕ) :=
  if q.1.headD false then some (carry q.1.tail,q.2)
  else variableNaturalBlockBitMap source width index (q.1.tail,q.2)
lemma native_carriedVariableBlockBitMap (carry source : Word → Word) (width index : Word → ℕ)
    (hc : ComputableTidilyInPolyTime carry encBits encBits)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hi : ComputableTidilyInPolyTime index encBits encNat) :
    ComputableTidilyInPolyTime (carriedVariableBlockBitMap carry source width index)
      (encPair encBits encNat) (encOption (encPair encBits encNat)) := by
  have hq:=id' (encIn:=encPair encBits encNat)
  have hx:=bitsTail.comp hq.fst'
  have hCarry:=(optionSome (encPair encBits encNat)).comp ((hc.comp hx).prod hq.snd')
  have hBlock:=(native_variableNaturalBlockBitMap source width index hs hw hi).comp (hx.prod hq.snd')
  have hMode:=(headD (encA:=encBool) (encL:=encBits) false).comp hq.fst'
  exact (hMode.cond hCarry hBlock).of_enc_eq (fun _=>rfl)
lemma AtCHLevel.carried_variable_natural_bit_block {G : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalBitLanguage G)) (F : Word → ℕ)
    (carry source : Word → Word) (width index : Word → ℕ)
    (hc : ComputableTidilyInPolyTime carry encBits encBits)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hi : ComputableTidilyInPolyTime index encBits encNat)
    (hCarry : ∀ x,G (carry x)=F x) :
    AtCHLevel (j+2) (NaturalBitLanguage
      (carriedNativeBitData F (variableNaturalBitBlock G source width index))) := by
  apply hG.natural_bit_map (carriedVariableBlockBitMap carry source width index)
    (native_carriedVariableBlockBitMap carry source width index hc hs hw hi)
  intro x q
  unfold carriedNativeBitData carriedVariableBlockBitMap
  by_cases hm : x.headD false=true
  · simp only [hm,ite_true,Option.elim_some,hCarry]
  · simp only [Bool.eq_false_iff.mpr hm,Bool.false_eq_true,ite_false]
    exact variableNaturalBitBlock_bit G source width index x.tail q
end APSCounting893.Main
end Component_30

section Component_31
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
end Component_31

section Component_32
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
end Component_32

section Component_33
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
end Component_33

section Component_34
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
end Component_34

section Component_35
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
end Component_35

section Component_36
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
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_37

section Component_38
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
end Component_38

section Component_39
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
end Component_39

section Component_40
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
end Component_40

section Component_41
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
end Component_41

section Component_42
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
end Component_42

section Component_43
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
end Component_43

section Component_44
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
end Component_44

section Component_45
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
end Component_45

section Component_46
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma unframe_length_bound : ∀ w : Word,(unframe w).length ≤ w.length
  | []=>by simp [unframe]
  | false::w=>by simp [unframe]
  | [true]=>by simp [unframe]
  | true::b::w=>by
    have hh:=unframe_length_bound w
    simp only [unframe,List.length_cons]
    omega
lemma root_height_implies_word_height (F : Word → ℕ) (c d : ℕ)
    (h : ∀ w,(F w).bits.length ≤ 2^polyBound c d (unframe w).length) :
    ∀ w,(F w).bits.length ≤ 2^polyBound c d w.length := by
  intro w
  apply (h w).trans
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ (unframe_length_bound w)) d)
lemma polyBound_add_parameters_left (a b c d n : ℕ) : polyBound a b n ≤ polyBound (a+c) (b+d) n := by
  have hp : (n+1)^b ≤ (n+1)^(b+d):=Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.mul_le_mul_left a hp).trans (Nat.mul_le_mul_right _ (Nat.le_add_right a c))
lemma polyBound_add_parameters_right (a b c d n : ℕ) : polyBound c d n ≤ polyBound (a+c) (b+d) n := by
  simpa only [Nat.add_comm] using polyBound_add_parameters_left c d a b n
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma carried_linear_factor_coefficient_access
    (F N A : Word → ℕ) (a : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (H : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+1067) (NaturalBitLanguage H) ∧
      (∀ x,(H x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,H (true::x)=F x) ∧
      (∀ w,(H (false::w)).bits.length ≤ 2^polyBound C E (unframe w).length) ∧
      ∀ w,H (false::w)=(∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (a (unframe w,i.val)))).coeff (ofBits (dropFrame w)) := by
  classical
  let P:=linearFactorPackingInput N A a
  let W : Word → ℕ:=fun z=>linearFactorPackingWidth N A (unframe z)
  let point:=boundedLinearFactorPoint a A
  let bit:=nativePowerOfTwoBoundedAdditionBit W point
  have hW:=native_linearFactorPackingWidth N A hN hA
  have hWRoot : ComputableTidilyInPolyTime W encBits encNat:=hW.comp ComputableTidilyInPolyTime.unframe
  have hPoint:=native_boundedLinearFactorPoint a A ha hA
  have hNative:=native_powerOfTwoBoundedAdditionBit W point hWRoot hPoint
  have hBit : ∀ x q,bit (x,q)=(P x).testBit q := by
    intro x q
    exact (powerOfTwo_bounded_add_testBit (W x) (point x) q (linearFactorPackingInput_bound N A a x)).symm
  let U:=carriedNativeBitData F P
  have hUbits : AtCHLevel (j+2) (NaturalBitLanguage U):=hBits.carried_native_bit_data P bit hNative hBit
  obtain ⟨pC,pE,hPHeight⟩:=linearFactorPackingInput_height N A a hN hA
  have hUHeight:=carriedNativeBitData_two_heights F P c d pC pE hF hPHeight
  let child : Word × ℕ → Word:=fun q=>false::linearFactorPackingChild q
  have hChild : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits :=
    bitsCons (const false) native_linearFactorPackingChild
  obtain ⟨G,cG,dG,hGbits,hGHeight,hGCarry,hProduct⟩:=uniform_implicit_gate_product
    U N child (j+2) (c+pC) (d+pE) hUbits hUHeight hN hChild
  let carry : Word → Word:=fun x=>true::true::x
  let source : Word → Word:=fun w=>false::unframe w
  let width : Word → ℕ:=fun w=>linearFactorPackingWidth N A (unframe w)
  let index : Word → ℕ:=fun w=>ofBits (dropFrame w)
  let B:=variableNaturalBitBlock G source width index
  let H:=carriedNativeBitData F B
  have hCarry : ∀ x,G (carry x)=F x := by
    intro x
    rw [hGCarry]
    rfl
  have hCarryNative : ComputableTidilyInPolyTime carry encBits encBits :=
    bitsCons (const true) (bitsCons (const true) (id' (encIn:=encBits)))
  have hSource : ComputableTidilyInPolyTime source encBits encBits :=
    bitsCons (const false) ComputableTidilyInPolyTime.unframe
  have hWidth : ComputableTidilyInPolyTime width encBits encNat:=hWRoot
  have hIndex : ComputableTidilyInPolyTime index encBits encNat :=
    bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hHBits:=hGbits.carried_variable_natural_bit_block F carry source width index
    hCarryNative hSource hWidth hIndex hCarry
  have hBValue : ∀ w,B w < 2^linearFactorPackingWidth N A (unframe w) := by
    intro w
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨bC,bE,hBHeight⟩:=native_root_width_exponential_height (linearFactorPackingWidth N A) hW B hBValue
  have hHHeight:=carriedNativeBitData_two_heights F B c d bC bE hF
    (root_height_implies_word_height B bC bE hBHeight)
  refine ⟨H,c+bC,d+bE,?_,hHHeight,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using hHBits
  · intro x
    rfl
  · intro w
    change (B w).bits.length ≤ _
    exact (hBHeight w).trans
      (natural_height_enlarge bC bE (c+bC) (d+bE) (unframe w).length (by omega) (by omega))
  · intro w
    change (G (false::unframe w) >>> (linearFactorPackingWidth N A (unframe w)*ofBits (dropFrame w)))%
      2^linearFactorPackingWidth N A (unframe w)=_
    rw [Nat.shiftRight_eq_div_pow,hProduct]
    simp only [child,U,carriedNativeBitData,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,
      P,linearFactorPackingInput_child]
    have hPack:=naturalLinearFactors_coeff_packing
      (fun i : Fin (N (unframe w))=>min (a (unframe w,i.val)) (A (unframe w)))
      (A (unframe w)) (fun _=>min_le_right _ _) (ofBits (dropFrame w))
    have hPoly : (∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (min (a (unframe w,i.val)) (A (unframe w)))))=
        ∏ i : Fin (N (unframe w)),(Polynomial.X+Polynomial.C (a (unframe w,i.val))) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [min_eq_left (hBound _ _ i.isLt)]
    rw [hPoly] at hPack
    exact hPack
end APSCounting893.Main
end Component_47

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N A : Word → ℕ) (a : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (H : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+1067) (NaturalBitLanguage H) ∧
      (∀ x,(H x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,H (true::x)=F x) ∧
      (∀ w,(H (false::w)).bits.length ≤ 2^polyBound C E (unframe w).length) ∧
      ∀ w,H (false::w)=(∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (a (unframe w,i.val)))).coeff (ofBits (dropFrame w)) := by
  exact carried_linear_factor_coefficient_access F N A a j c d hBits hF hN hA ha hBound
