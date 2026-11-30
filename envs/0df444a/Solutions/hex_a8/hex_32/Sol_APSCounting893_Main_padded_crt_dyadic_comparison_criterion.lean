-- Prove2me | solution 1 for APSCounting893.Main.padded_crt_dyadic_comparison_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:09:51.658766+00:00
-- url     : https://prove2.me/submissions/1303174d-4466-4b8a-b571-570fd0eac2cc

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib
import Mathlib.Data.Nat.GCD.BigOperators
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4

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
end Component_4

section Component_5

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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

def paddedPrimeModulus {N : ℕ} (B : ℕ) (i : Fin N) : ℕ :=
  if i.val ∈ crtOddPrimeModuli B then i.val else 1

lemma paddedPrimeModulus_pos {N : ℕ} (B : ℕ) (i : Fin N) : 0 < paddedPrimeModulus B i := by
  unfold paddedPrimeModulus
  split_ifs with hi
  · exact (crtOddPrimeModuli_mem.mp hi).2.1.pos
  · decide

lemma paddedPrimeModulus_odd {N : ℕ} (B : ℕ) (i : Fin N) : Odd (paddedPrimeModulus B i) := by
  unfold paddedPrimeModulus
  split_ifs with hi
  · have hh := crtOddPrimeModuli_mem.mp hi
    exact hh.2.1.odd_of_ne_two hh.2.2
  · decide

lemma paddedPrimeModulus_coprime {N : ℕ} (B : ℕ) :
    Pairwise (fun i j : Fin N => Nat.Coprime (paddedPrimeModulus B i) (paddedPrimeModulus B j)) := by
  intro i j hij
  unfold paddedPrimeModulus
  split_ifs with hi hj hj
  · have hpi := (crtOddPrimeModuli_mem.mp hi).2.1
    have hpj := (crtOddPrimeModuli_mem.mp hj).2.1
    apply hpi.coprime_iff_not_dvd.mpr
    intro hd
    have he : i.val=j.val := (hpj.eq_one_or_self_of_dvd i.val hd).resolve_left hpi.ne_one
    exact hij (Fin.ext he)
  · exact Nat.coprime_one_right _
  · exact Nat.coprime_one_left _
  · decide

lemma paddedPrimeModulus_product (B N : ℕ) (hBN : B < N) :
    (∏ i : Fin N,paddedPrimeModulus B i)=crtOddPrimeProduct B := by
  classical
  unfold paddedPrimeModulus
  rw [Fin.prod_univ_eq_prod_range (fun q : ℕ => if q ∈ crtOddPrimeModuli B then q else 1) N]
  rw [←Finset.prod_filter]
  have hs : (Finset.range N).filter (fun q => q ∈ crtOddPrimeModuli B)=crtOddPrimeModuli B := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => h.2,fun h => ⟨((crtOddPrimeModuli_mem.mp h).1.trans_lt hBN),h⟩⟩
  rw [hs]
  rfl

lemma paddedPrimeModulus_cofactor {N : ℕ} (B : ℕ) (hBN : B < N) (i : Fin N)
    (hi : i.val ∈ crtOddPrimeModuli B) :
    (∏ j ∈ Finset.univ.erase i,paddedPrimeModulus B j)=crtOddPrimeCofactor B i.val := by
  have hpos : 0 < i.val := (crtOddPrimeModuli_mem.mp hi).2.1.pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    i.val*(∏ j ∈ Finset.univ.erase i,paddedPrimeModulus B j)=
        paddedPrimeModulus B i*(∏ j ∈ Finset.univ.erase i,paddedPrimeModulus B j) := by
          rw [paddedPrimeModulus,if_pos hi]
    _ = ∏ j : Fin N,paddedPrimeModulus B j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    _ = crtOddPrimeProduct B := paddedPrimeModulus_product B N hBN
    _ = i.val*crtOddPrimeCofactor B i.val := (crtOddPrimeCofactor_identity hi).symm

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main

lemma fractional_part_bounded_approximation (r : ℤ) (x u delta : ℚ)
    (hx : 0 ≤ x) (hdelta : 0 ≤ delta) (hupper : x+delta<1)
    (hlo : (r : ℚ)+x-delta ≤ u) (hhi : u ≤ (r : ℚ)+x) :
    x ≤ Int.fract (u+delta) ∧ Int.fract (u+delta) ≤ x+delta := by
  have hf : Int.floor (u+delta)=r := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num only [Int.cast_add,Int.cast_one] <;> linarith
  rw [Int.fract,hf]
  constructor <;> linarith

lemma fractional_part_margin_comparison (r s : ℤ) (x y u v delta : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hdelta : 0 ≤ delta)
    (hxu : x+delta<1) (hyu : y+delta<1)
    (hulo : (r : ℚ)+x-delta ≤ u) (huhi : u ≤ (r : ℚ)+x)
    (hvlo : (s : ℚ)+y-delta ≤ v) (hvhi : v ≤ (s : ℚ)+y)
    (hsep : x<y → x+2*delta<y) :
    Int.fract (u+delta)+delta<Int.fract (v+delta) ↔ x<y := by
  obtain ⟨hux,hxu'⟩ := fractional_part_bounded_approximation r x u delta hx hdelta hxu hulo huhi
  obtain ⟨hvy,hyv⟩ := fractional_part_bounded_approximation s y v delta hy hdelta hyu hvlo hvhi
  constructor
  · intro h;linarith
  · intro h
    have hs := hsep h
    linarith

lemma rational_grid_fractional_comparison (M X Y : ℕ) (hM : 0 < M)
    (hX : X < M) (hY : Y < M) (r s : ℤ) (u v delta : ℚ)
    (hd0 : 0 ≤ delta) (hd : 2*(M : ℚ)*delta<1)
    (hulo : (r : ℚ)+(X : ℚ)/M-delta ≤ u) (huhi : u ≤ (r : ℚ)+(X : ℚ)/M)
    (hvlo : (s : ℚ)+(Y : ℚ)/M-delta ≤ v) (hvhi : v ≤ (s : ℚ)+(Y : ℚ)/M) :
    Int.fract (u+delta)+delta<Int.fract (v+delta) ↔ X<Y := by
  have hMq : (0 : ℚ)<M := by exact_mod_cast hM
  have hXq : (X : ℚ)+1≤M := by exact_mod_cast hX
  have hYq : (Y : ℚ)+1≤M := by exact_mod_cast hY
  have hx : (X : ℚ)/M+delta<1 := by
    have hh : (X : ℚ)+delta*M<(1 : ℚ)*M := by nlinarith
    have hh' : ((X : ℚ)+delta*M)/M<1 := (div_lt_iff₀ hMq).mpr hh
    simpa only [add_div,mul_div_cancel_right₀ delta hMq.ne'] using hh'
  have hy : (Y : ℚ)/M+delta<1 := by
    have hh : (Y : ℚ)+delta*M<(1 : ℚ)*M := by nlinarith
    have hh' : ((Y : ℚ)+delta*M)/M<1 := (div_lt_iff₀ hMq).mpr hh
    simpa only [add_div,mul_div_cancel_right₀ delta hMq.ne'] using hh'
  have he := fractional_part_margin_comparison r s ((X : ℚ)/M) ((Y : ℚ)/M) u v delta
    (by positivity) (by positivity) hd0 hx hy hulo huhi hvlo hvhi (by
      intro h
      have hXY : X<Y := by exact_mod_cast (div_lt_div_iff_of_pos_right hMq).mp h
      have hXYq : (X : ℚ)+1≤Y := by exact_mod_cast hXY
      have hh : (X : ℚ)+(2*delta)*M<Y := by nlinarith
      have ht := (div_lt_div_iff_of_pos_right hMq).mpr hh
      simpa only [add_div,mul_div_cancel_right₀ (2*delta) hMq.ne'] using ht)
  rw [he]
  constructor
  · intro h;exact_mod_cast (div_lt_div_iff_of_pos_right hMq).mp h
  · intro h;apply (div_lt_div_iff_of_pos_right hMq).mpr;exact_mod_cast h

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma crt_fractional_sum_identity {ι : Type} [Fintype ι]
    (M X : ℕ) (hM : 0 < M) (p C a h : ι → ℕ)
    (hp : ∀ i,0 < p i) (hC : ∀ i,p i*C i=M)
    (hres : (∑ i,a i*h i*C i)%M=X) :
    ∃ r : ℕ,(∑ i,((a i*h i : ℕ) : ℚ)/(p i : ℚ))=(r : ℚ)+(X : ℚ)/M := by
  let S := ∑ i,a i*h i*C i
  have he : (∑ i,((a i*h i : ℕ) : ℚ)/(p i : ℚ))=(S : ℚ)/M := by
    rw [show (S : ℚ)=∑ i,((a i*h i*C i : ℕ) : ℚ) by simp [S],Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hpi : (p i : ℚ)≠0 := by exact_mod_cast (hp i).ne'
    have hMi : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
    have hCi : (p i : ℚ)*(C i : ℚ)=M := by exact_mod_cast hC i
    simp only [Nat.cast_mul]
    field_simp
    rw [←hCi]
    ring
  refine ⟨S/M,?_⟩
  rw [he]
  have hSM : S%M=X := hres
  have hx := Nat.mod_add_div S M
  rw [hSM] at hx
  have hxq : (S : ℚ)=(X : ℚ)+(M : ℚ)*(S/M : ℕ) := by exact_mod_cast hx.symm
  rw [hxq]
  have hMn : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  field_simp
  <;> ring

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma rational_binary_truncation_bounds (b p H : ℕ) (hp : 0 < p) :
    0 ≤ (b : ℚ)/p-((b*2^H/p : ℕ) : ℚ)/(2^H : ℕ) ∧
      (b : ℚ)/p-((b*2^H/p : ℕ) : ℚ)/(2^H : ℕ) < 1/((2^H : ℕ) : ℚ) := by
  let Q := b*2^H/p
  have hscale : (0 : ℚ)<(2^H : ℕ) := by positivity
  have hpq : (0 : ℚ)<p := by exact_mod_cast hp
  have hlo : (Q : ℚ)*(p : ℚ) ≤ (b : ℚ)*((2^H : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (b*2^H) p
  have hhi : (b : ℚ)*((2^H : ℕ) : ℚ) < ((Q : ℚ)+1)*(p : ℚ) := by
    have h := Nat.lt_mul_div_succ (b*2^H) hp
    dsimp only [Q]
    exact_mod_cast (by nlinarith : b*2^H<(b*2^H/p+1)*p)
  have hl : (Q : ℚ)/((2^H : ℕ) : ℚ) ≤ (b : ℚ)/p :=
    (div_le_div_iff₀ hscale hpq).mpr hlo
  have hu : (b : ℚ)/p < ((Q : ℚ)+1)/((2^H : ℕ) : ℚ) :=
    (div_lt_div_iff₀ hpq hscale).mpr hhi
  rw [add_div] at hu
  exact ⟨sub_nonneg.mpr hl,by linarith⟩

lemma rational_binary_sum_truncation_bounds {ι : Type} [Fintype ι]
    (b p : ι → ℕ) (H : ℕ) (hp : ∀ i,0 < p i) :
    0 ≤ (∑ i,(b i : ℚ)/(p i : ℚ))-
      ((∑ i,b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ) ∧
    (∑ i,(b i : ℚ)/(p i : ℚ))-((∑ i,b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ) <
      ((Fintype.card ι : ℚ)+1)/((2^H : ℕ) : ℚ) := by
  have he : (∑ i,(b i : ℚ)/(p i : ℚ))-((∑ i,b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ)=
      ∑ i,((b i : ℚ)/(p i : ℚ)-((b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ)) := by
    rw [Nat.cast_sum,Finset.sum_div,Finset.sum_sub_distrib]
  rw [he]
  constructor
  · exact Finset.sum_nonneg (fun i _ => (rational_binary_truncation_bounds _ _ H (hp i)).1)
  · have hh := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => (rational_binary_truncation_bounds (b i) (p i) H (hp i)).2.le)
    have hpos : (0 : ℚ)<1/((2^H : ℕ) : ℚ) := by positivity
    have hcard : (∑ _i : ι,(1 : ℚ)/((2^H : ℕ) : ℚ))=(Fintype.card ι : ℚ)/((2^H : ℕ) : ℚ) := by simp [div_eq_mul_inv]
    rw [hcard] at hh
    apply hh.trans_lt
    rw [add_div]
    linarith

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma fractional_part_nat_ratio (N D : ℕ) (hD : 0 < D) :
    Int.fract ((N : ℚ)/D)=((N%D : ℕ) : ℚ)/D := by
  exact Int.fract_div_natCast_eq_div_natCast_mod

lemma dyadic_fractional_margin_comparison (A B D K : ℕ) (hD : 0 < D) :
    (Int.fract (((A : ℚ)+(K : ℚ))/D)+(K : ℚ)/D<
      Int.fract (((B : ℚ)+(K : ℚ))/D)) ↔
      (A+K)%D+K<(B+K)%D := by
  have hDq : (0 : ℚ)<D := by exact_mod_cast hD
  rw [show (A : ℚ)+(K : ℚ)=((A+K : ℕ) : ℚ) by push_cast;rfl,
    show (B : ℚ)+(K : ℚ)=((B+K : ℕ) : ℚ) by push_cast;rfl,
    fractional_part_nat_ratio _ _ hD,fractional_part_nat_ratio _ _ hD,←add_div]
  rw [div_lt_div_iff_of_pos_right hDq]
  exact_mod_cast Iff.rfl

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma crt_dyadic_comparison {ι : Type} [Fintype ι]
    (M X Y H : ℕ) (hM : 0 < M) (hX : X<M) (hY : Y<M)
    (p C a b h : ι → ℕ) (hp : ∀ i,0 < p i) (hC : ∀ i,p i*C i=M)
    (hresX : (∑ i,a i*h i*C i)%M=X) (hresY : (∑ i,b i*h i*C i)%M=Y)
    (hprecision : 2*M*(Fintype.card ι+1)<2^H) :
    let A := ∑ i,(a i*h i)*2^H/p i
    let B := ∑ i,(b i*h i)*2^H/p i
    let K := Fintype.card ι+1
    X<Y ↔ (A+K)%2^H+K<(B+K)%2^H := by
  classical
  let A := ∑ i,(a i*h i)*2^H/p i
  let B := ∑ i,(b i*h i)*2^H/p i
  let K := Fintype.card ι+1
  let D := 2^H
  let delta : ℚ := (K : ℚ)/D
  let u : ℚ := (A : ℚ)/D
  let v : ℚ := (B : ℚ)/D
  have hD : 0<D := by dsimp [D];positivity
  have hDq : (0 : ℚ)<D := by exact_mod_cast hD
  obtain ⟨r,hr⟩ := crt_fractional_sum_identity M X hM p C a h hp hC hresX
  obtain ⟨s,hs⟩ := crt_fractional_sum_identity M Y hM p C b h hp hC hresY
  obtain ⟨hxlo,hxhi⟩ := rational_binary_sum_truncation_bounds (fun i => a i*h i) p H hp
  obtain ⟨hylo,hyhi⟩ := rational_binary_sum_truncation_bounds (fun i => b i*h i) p H hp
  change 0≤(∑ i,((a i*h i : ℕ) : ℚ)/(p i : ℚ))-u at hxlo
  change 0≤(∑ i,((b i*h i : ℕ) : ℚ)/(p i : ℚ))-v at hylo
  have hK : ((Fintype.card ι : ℚ)+1)/((2^H : ℕ) : ℚ)=delta := by simp [delta,K,D]
  rw [hr] at hxlo hxhi
  rw [hs] at hylo hyhi
  rw [hK] at hxhi hyhi
  have hd0 : 0≤delta := by dsimp [delta];positivity
  have hd : 2*(M : ℚ)*delta<1 := by
    dsimp only [delta]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hDq).mpr
    norm_num only [one_mul]
    exact_mod_cast hprecision
  have hc := rational_grid_fractional_comparison M X Y hM hX hY (r : ℤ) (s : ℤ) u v delta
    hd0 hd (by simp only [Int.cast_natCast];linarith) (by simp only [Int.cast_natCast];linarith)
    (by simp only [Int.cast_natCast];linarith) (by simp only [Int.cast_natCast];linarith)
  have hu : u+delta=((A : ℚ)+(K : ℚ))/D := by dsimp [u,delta];ring
  have hv : v+delta=((B : ℚ)+(K : ℚ))/D := by dsimp [v,delta];ring
  rw [hu,hv] at hc
  exact hc.symm.trans (dyadic_fractional_margin_comparison A B D K hD)

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma modEq_finset_product {ι : Type} [DecidableEq ι] (p : ι → ℕ) (T : Finset ι)
    (hco : ∀ i ∈ T,∀ j ∈ T,i≠j → Nat.Coprime (p i) (p j)) (a b : ℕ) :
    Nat.ModEq (∏ i ∈ T,p i) a b ↔ ∀ i ∈ T,Nat.ModEq (p i) a b := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i T hi ih =>
    have hc : Nat.Coprime (p i) (∏ j ∈ T,p j) := Nat.Coprime.prod_right (fun j hj =>
      hco i (by simp) j (by simp [hj]) (fun he => hi (by simpa only [he] using hj)))
    have ht : ∀ k ∈ T,∀ j ∈ T,k≠j → Nat.Coprime (p k) (p j) :=
      fun k hk j hj hkj => hco k (by simp [hk]) j (by simp [hj]) hkj
    rw [Finset.prod_insert hi,←Nat.modEq_and_modEq_iff_modEq_mul hc,ih ht]
    simp

lemma chinese_remainder_reconstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (p h : ι → ℕ) (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (X : ℕ) (hX : X < ∏ i,p i)
    (hinv : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i)) :
    (∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j))%(∏ i,p i)=X := by
  let S := ∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j)
  have hs (i : ι) : Nat.ModEq (p i) S X := by
    have hz : (S : ZMod (p i))=(X : ZMod (p i)) := by
      dsimp only [S]
      rw [Nat.cast_sum,Finset.sum_eq_single i]
      · have hi : ((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))=1 := by
          have hh := (ZMod.natCast_eq_natCast_iff' _ _ (p i)).mpr (hinv i)
          simpa only [Nat.cast_mul,Nat.cast_one] using hh
        simp only [Nat.cast_mul,ZMod.natCast_mod]
        calc
          _ = (X : ZMod (p i))*(((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))) := by ring
          _ = _ := by rw [hi,mul_one]
      · intro j hj hji
        have hd : p i ∣ ∏ k ∈ Finset.univ.erase j,p k := Finset.dvd_prod_of_mem _
          (by simp only [Finset.mem_erase,Finset.mem_univ,and_true];exact hji.symm)
        have hz : ((∏ k ∈ Finset.univ.erase j,p k : ℕ) : ZMod (p i))=0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hd
        simp only [Nat.cast_mul,hz,mul_zero]
      · simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  have hh := (modEq_finset_product p Finset.univ (fun i _ j _ hij => hco hij) S X).mpr (fun i _ => hs i)
  change S%(∏ i,p i)=X%(∏ i,p i) at hh
  exact hh.trans (Nat.mod_eq_of_lt hX)

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma crt_basis_dyadic_comparison {ι : Type} [Fintype ι] [DecidableEq ι]
    (p h : ι → ℕ) (hp : ∀ i,0 < p i)
    (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (hinv : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i))
    (X Y H : ℕ) (hX : X<∏ i,p i) (hY : Y<∏ i,p i)
    (hprecision : 2*(∏ i,p i)*(Fintype.card ι+1)<2^H) :
    let A := ∑ i,((X%p i)*h i)*2^H/p i
    let B := ∑ i,((Y%p i)*h i)*2^H/p i
    let K := Fintype.card ι+1
    X<Y ↔ (A+K)%2^H+K<(B+K)%2^H := by
  have hM : 0<∏ i,p i := Finset.prod_pos (fun i _ => hp i)
  have hC : ∀ i,p i*(∏ j ∈ Finset.univ.erase i,p j)=∏ i,p i := by
    intro i
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  exact crt_dyadic_comparison _ X Y H hM hX hY p
    (fun i => ∏ j ∈ Finset.univ.erase i,p j) (fun i => X%p i) (fun i => Y%p i) h hp hC
    (chinese_remainder_reconstruction p h hco X hX hinv)
    (chinese_remainder_reconstruction p h hco Y hY hinv) hprecision

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma padded_crt_dyadic_comparison (B N H X Y : ℕ) (hBN : B < N)
    (h : Fin N → ℕ)
    (hinv : ∀ i : Fin N,i.val ∈ crtOddPrimeModuli B →
      ((crtOddPrimeCofactor B i.val)*h i)%i.val=1%i.val)
    (hX : X < crtOddPrimeProduct B) (hY : Y < crtOddPrimeProduct B)
    (hprecision : 2*crtOddPrimeProduct B*(N+1) < 2^H) :
    let A := ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((X%i.val)*h i)*2^H/i.val else 0
    let C := ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((Y%i.val)*h i)*2^H/i.val else 0
    X < Y ↔ (A+(N+1))%2^H+(N+1) < (C+(N+1))%2^H := by
  classical
  let p := paddedPrimeModulus (N:=N) B
  have hp : ∀ i,0 < p i := paddedPrimeModulus_pos B
  have hco : Pairwise (fun i j : Fin N => Nat.Coprime (p i) (p j)) := paddedPrimeModulus_coprime B
  have hprod : (∏ i : Fin N,p i)=crtOddPrimeProduct B := paddedPrimeModulus_product B N hBN
  have hi : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%p i=1%p i := by
    intro i
    by_cases hm : i.val ∈ crtOddPrimeModuli B
    · rw [paddedPrimeModulus_cofactor B hBN i hm]
      simpa only [p,paddedPrimeModulus,if_pos hm] using hinv i hm
    · simp only [p,paddedPrimeModulus,if_neg hm,Nat.mod_one]
  have hsum (Z : ℕ) :
      (∑ i : Fin N,((Z%p i)*h i)*2^H/p i)=
        ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((Z%i.val)*h i)*2^H/i.val else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : i.val ∈ crtOddPrimeModuli B
    · simp only [p,paddedPrimeModulus,if_pos hm]
    · simp only [p,paddedPrimeModulus,if_neg hm,Nat.mod_one,zero_mul,Nat.zero_div]
  have hh := crt_basis_dyadic_comparison p h hp hco hi X Y H
    (by simpa only [hprod] using hX) (by simpa only [hprod] using hY)
    (by simpa only [hprod,Fintype.card_fin] using hprecision)
  simpa only [hsum,Fintype.card_fin] using hh

end APSCounting893.Main
end Component_20

open APSCounting893.Main
theorem solution (B N H X Y : ℕ) (hBN : B < N)
    (h : Fin N → ℕ)
    (hinv : ∀ i : Fin N,i.val ∈ crtOddPrimeModuli B →
      ((crtOddPrimeCofactor B i.val)*h i)%i.val=1%i.val)
    (hX : X < crtOddPrimeProduct B) (hY : Y < crtOddPrimeProduct B)
    (hprecision : 2*crtOddPrimeProduct B*(N+1) < 2^H) :
    let A := ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((X%i.val)*h i)*2^H/i.val else 0
    let C := ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((Y%i.val)*h i)*2^H/i.val else 0
    X < Y ↔ (A+(N+1))%2^H+(N+1) < (C+(N+1))%2^H := by
  exact padded_crt_dyadic_comparison B N H X Y hBN h hinv hX hY hprecision
