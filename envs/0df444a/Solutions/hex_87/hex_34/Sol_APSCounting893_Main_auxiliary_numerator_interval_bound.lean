-- Prove2me | solution 1 for APSCounting893.Main.auxiliary_numerator_interval_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:59:52.64768+00:00
-- url     : https://prove2.me/submissions/4858318a-5d28-4d4d-847c-bd21b60a73cd

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_08.hex_80.Def_APSCounting893_Main_ExtendedCRTPrimeProducts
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
import Theorems.hex_bb.hex_98.Thm_APSCounting893_Main_ranked_auxiliary_block_is_interval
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
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open scoped BigOperators

lemma crtOddPrimeModuli_mono {A B : ℕ} (h : A≤B) : crtOddPrimeModuli A ⊆ crtOddPrimeModuli B := by
  intro p hp
  obtain ⟨ha,hp,h2⟩ := crtOddPrimeModuli_mem.mp hp
  exact crtOddPrimeModuli_mem.mpr ⟨ha.trans h,hp,h2⟩

lemma crtInterval_product_identity (A B : ℕ) (hAB : A≤B) :
    crtOddPrimeProduct A*(∏ p ∈ crtOddPrimeModuli B \ crtOddPrimeModuli A,p)=crtOddPrimeProduct B := by
  simpa only [crtOddPrimeProduct,Nat.mul_comm] using Finset.prod_sdiff (f:=fun p : ℕ => p) (crtOddPrimeModuli_mono hAB)

lemma crtInterval_cofactor_identity (A B p : ℕ) (hAB : A≤B) :
    crtOddPrimeCofactor A p*(∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r)=
      crtOddPrimeCofactor B p := by
  have hsub : (crtOddPrimeModuli A).erase p ⊆ (crtOddPrimeModuli B).erase p := by
    intro r hr
    obtain ⟨hrp,hr⟩ := Finset.mem_erase.mp hr
    exact Finset.mem_erase.mpr ⟨hrp,crtOddPrimeModuli_mono hAB hr⟩
  have he : (crtOddPrimeModuli B).erase p \ (crtOddPrimeModuli A).erase p=
      (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p := by
    ext r
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    tauto
  have hh := Finset.prod_sdiff (f:=fun r : ℕ => r) hsub
  rw [he] at hh
  simpa only [crtOddPrimeCofactor,Nat.mul_comm] using hh

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5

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
end Component_5

section Component_6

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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma extendedCRTPrimeModuli_mem (B q p : ℕ) :
    p ∈ extendedCRTPrimeModuli B q ↔ (q≠0 ∧ p=q) ∨ p ∈ crtOddPrimeModuli B := by
  unfold extendedCRTPrimeModuli
  by_cases hq : q=0 <;> simp [hq,eq_comm]

lemma extendedCRTPrimeModuli_prime (B q : ℕ) (hq : ValidExtendedCRTPrime B q)
    (p : ℕ) (hp : p ∈ extendedCRTPrimeModuli B q) : p.Prime := by
  rcases (extendedCRTPrimeModuli_mem B q p).mp hp with ⟨hq0,rfl⟩|hp
  · exact (hq.resolve_left hq0).1
  · exact (crtOddPrimeModuli_mem.mp hp).2.1

lemma extendedCRTPrimeProduct_formula (B q : ℕ) (hq : ValidExtendedCRTPrime B q) :
    extendedCRTPrimeProduct B q=if q=0 then crtOddPrimeProduct B else q*crtOddPrimeProduct B := by
  unfold extendedCRTPrimeProduct extendedCRTPrimeModuli
  by_cases h0 : q=0
  · simp only [if_pos h0]
    rfl
  · have hn : q ∉ crtOddPrimeModuli B := (hq.resolve_left h0).2
    rw [if_neg h0,if_neg h0,Finset.prod_insert hn]
    rfl

lemma extendedCRTPrimeCofactor_formula (B q p : ℕ) (hq : ValidExtendedCRTPrime B q) :
    extendedCRTPrimeCofactor B q p=
      if q=0 then crtOddPrimeCofactor B p else
        if p=q then crtOddPrimeProduct B else q*crtOddPrimeCofactor B p := by
  unfold extendedCRTPrimeCofactor extendedCRTPrimeModuli
  by_cases h0 : q=0
  · simp only [if_pos h0]
    rfl
  · have hn : q ∉ crtOddPrimeModuli B := (hq.resolve_left h0).2
    rw [if_neg h0,if_neg h0]
    by_cases hpq : p=q
    · subst p
      rw [if_pos rfl,Finset.erase_insert hn]
      rfl
    · rw [if_neg hpq,Finset.erase_insert_of_ne (Ne.symm hpq)]
      rw [Finset.prod_insert (by exact fun h => hn (Finset.mem_of_mem_erase h))]
      rfl

lemma extendedCRTPrimeCofactor_coprime (B q p : ℕ) (hq : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) : Nat.Coprime p (extendedCRTPrimeCofactor B q p) := by
  have hpp := extendedCRTPrimeModuli_prime B q hq p hp
  unfold extendedCRTPrimeCofactor
  apply Nat.Coprime.prod_right
  intro r hr
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
  have hrp := extendedCRTPrimeModuli_prime B q hq r hr
  apply hpp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p=r := (hrp.eq_one_or_self_of_dvd p hd).resolve_left hpp.ne_one
  exact hne he.symm

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPrimeBlockModuli_mem (A B p : ℕ) : p ∈ crtPrimeBlockModuli A B ↔ A<p ∧ p≤B ∧ p.Prime ∧ p≠2 := by
  simp only [crtPrimeBlockModuli,Finset.mem_sdiff,crtOddPrimeModuli_mem]
  constructor
  · rintro ⟨⟨hB,hp,h2⟩,hA⟩
    have hnot : ¬p≤A := fun h => hA ⟨h,hp,h2⟩
    exact ⟨by omega,hB,hp,h2⟩
  · rintro ⟨hA,hB,hp,h2⟩
    exact ⟨⟨hB,hp,h2⟩,fun h => (by omega : ¬p≤A) h.1⟩

lemma crtPrimeBlockExtendedModuli_mem (A B q p : ℕ) :
    p ∈ crtPrimeBlockExtendedModuli A B q ↔ (q≠0 ∧ p=q) ∨ p ∈ crtPrimeBlockModuli A B := by
  unfold crtPrimeBlockExtendedModuli
  by_cases hq : q=0 <;> simp [hq,eq_comm]

lemma crtPrimeBlockExtendedModuli_prime (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q)
    (p : ℕ) (hp : p ∈ crtPrimeBlockExtendedModuli A B q) : p.Prime := by
  rcases (crtPrimeBlockExtendedModuli_mem A B q p).mp hp with ⟨hq,rfl⟩|hp
  · exact (hv.resolve_left hq).1
  · exact (crtPrimeBlockModuli_mem A B p).mp hp |>.2.2.1

lemma crtPrimeBlockExtendedModuli_subset (A B q : ℕ) :
    crtPrimeBlockExtendedModuli A B q ⊆ extendedCRTPrimeModuli B q := by
  intro p hp
  apply (extendedCRTPrimeModuli_mem B q p).mpr
  rcases (crtPrimeBlockExtendedModuli_mem A B q p).mp hp with h|hp
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mp hp).1

lemma crtPrimeBlockExtendedProduct_formula (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) :
    crtPrimeBlockExtendedProduct A B q=if q=0 then crtPrimeBlockProduct A B else q*crtPrimeBlockProduct A B := by
  unfold crtPrimeBlockExtendedProduct crtPrimeBlockExtendedModuli
  by_cases hq : q=0
  · rw [if_pos hq,if_pos hq]
    rfl
  · rw [if_neg hq,if_neg hq,Finset.prod_insert (hv.resolve_left hq).2]
    rfl

lemma crtPrimeBlockExtendedCofactor_formula (A B q p : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) :
    crtPrimeBlockExtendedCofactor A B q p=
      if q=0 ∨ p=q then crtPrimeBlockCofactor A B p else q*crtPrimeBlockCofactor A B p := by
  unfold crtPrimeBlockExtendedCofactor crtPrimeBlockExtendedModuli
  by_cases hq : q=0
  · rw [if_pos hq,if_pos (Or.inl hq)]
    rfl
  · rw [if_neg hq]
    have hn := (hv.resolve_left hq).2
    by_cases hpq : p=q
    · subst p
      rw [if_pos (Or.inr rfl),Finset.erase_insert hn]
      rw [crtPrimeBlockCofactor,Finset.erase_eq_of_notMem hn]
    · rw [if_neg (by tauto),Finset.erase_insert_of_ne (Ne.symm hpq)]
      rw [Finset.prod_insert (fun h => hn (Finset.mem_of_mem_erase h))]
      rfl

lemma crtPrimeBlockExtendedProduct_pos (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) :
    0<crtPrimeBlockExtendedProduct A B q := by
  apply Finset.prod_pos
  intro p hp
  exact (crtPrimeBlockExtendedModuli_prime A B q hv p hp).pos

end APSCounting893.Main
end Component_14

section Component_15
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
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma extendedCRT_inverse_exists (B q p : ℕ) (hv : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) :
    ∃ h : ℕ,h < p ∧ ((extendedCRTPrimeCofactor B q p%p)*h)%p=1 := by
  have hpp := extendedCRTPrimeModuli_prime B q hv p hp
  obtain ⟨h,hh,he⟩ := coprime_bounded_inverse (extendedCRTPrimeCofactor B q p) p hpp.pos
    (extendedCRTPrimeCofactor_coprime B q p hv hp).symm
  refine ⟨h,hh,?_⟩
  rw [Nat.mod_mul_mod]
  simpa only [Nat.mod_eq_of_lt hpp.one_lt] using he

lemma extendedCRT_inverse_unique (B q p h₁ h₂ : ℕ) (hv : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) (h₁p : h₁ < p) (h₂p : h₂ < p)
    (h₁i : ((extendedCRTPrimeCofactor B q p%p)*h₁)%p=1)
    (h₂i : ((extendedCRTPrimeCofactor B q p%p)*h₂)%p=1) : h₁=h₂ := by
  rw [Nat.mod_mul_mod] at h₁i h₂i
  have hm : extendedCRTPrimeCofactor B q p*h₁ ≡ extendedCRTPrimeCofactor B q p*h₂ [MOD p] :=
    h₁i.trans h₂i.symm
  have hg : Nat.gcd p (extendedCRTPrimeCofactor B q p)=1 := extendedCRTPrimeCofactor_coprime B q p hv hp
  exact (Nat.ModEq.cancel_left_of_coprime hg hm).eq_of_lt_of_lt h₁p h₂p

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open scoped BigOperators

lemma selectedCRT_cofactor_coprime (S : Finset ℕ) (hS : ∀ r ∈ S,r.Prime) (p : ℕ) (hp : p.Prime) :
    Nat.Coprime p (∏ r ∈ S.erase p,r) := by
  apply Nat.Coprime.prod_right
  intro r hr
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p=r := ((hS r hr).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
  exact hne he.symm

lemma selectedCRT_inverse_exists (S : Finset ℕ) (hS : ∀ r ∈ S,r.Prime) (p : ℕ) (hp : p.Prime) :
    ∃ h,h<p ∧ (((∏ r ∈ S.erase p,r)%p)*h)%p=1 := by
  obtain ⟨h,hh,he⟩ := coprime_bounded_inverse (∏ r ∈ S.erase p,r) p hp.pos (selectedCRT_cofactor_coprime S hS p hp).symm
  refine ⟨h,hh,?_⟩
  rw [Nat.mod_mul_mod]
  simpa only [Nat.mod_eq_of_lt hp.one_lt] using he

lemma selectedCRT_inverse_unique (S : Finset ℕ) (hS : ∀ r ∈ S,r.Prime) (p h₁ h₂ : ℕ) (hp : p.Prime)
    (h₁p : h₁<p) (h₂p : h₂<p)
    (h₁i : (((∏ r ∈ S.erase p,r)%p)*h₁)%p=1) (h₂i : (((∏ r ∈ S.erase p,r)%p)*h₂)%p=1) : h₁=h₂ := by
  rw [Nat.mod_mul_mod] at h₁i h₂i
  have hm : Nat.ModEq p ((∏ r ∈ S.erase p,r)*h₁) ((∏ r ∈ S.erase p,r)*h₂) := h₁i.trans h₂i.symm
  exact (Nat.ModEq.cancel_left_of_coprime (selectedCRT_cofactor_coprime S hS p hp) hm).eq_of_lt_of_lt h₁p h₂p

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crt_prime_block_modulus_pos (A B : ℕ) : 0<crtPrimeBlockProduct A B := by
  apply Finset.prod_pos
  intro p hp
  exact ((crtPrimeBlockModuli_mem A B p).mp hp).2.2.1.pos

lemma lower_prime_not_in_block (A B p : ℕ) (hp : p ∈ crtOddPrimeModuli A) : p ∉ crtPrimeBlockModuli A B := by
  intro h
  have hA := (crtOddPrimeModuli_mem.mp hp).1
  have hB := ((crtPrimeBlockModuli_mem A B p).mp h).1
  omega

lemma prime_block_cofactor_eq_product (A B p : ℕ) (hp : p ∉ crtPrimeBlockModuli A B) :
    crtPrimeBlockCofactor A B p=crtPrimeBlockProduct A B := by
  unfold crtPrimeBlockCofactor crtPrimeBlockProduct
  rw [Finset.erase_eq_of_notMem hp]

lemma prime_block_product_coprime_lower (A B p : ℕ) (hp : p ∈ crtOddPrimeModuli A) :
    Nat.Coprime (crtPrimeBlockProduct A B) p := by
  have hprime := (crtOddPrimeModuli_mem.mp hp).2.1
  have hS : ∀ r ∈ crtPrimeBlockModuli A B,r.Prime := fun r hr => ((crtPrimeBlockModuli_mem A B r).mp hr).2.2.1
  have hh := selectedCRT_cofactor_coprime (crtPrimeBlockModuli A B) hS p hprime
  change Nat.Coprime p (crtPrimeBlockCofactor A B p) at hh
  rw [prime_block_cofactor_eq_product A B p (lower_prime_not_in_block A B p hp)] at hh
  exact hh.symm

lemma prime_block_quotient_bound (A B X : ℕ) (hAB : A≤B) (hX : X<crtOddPrimeProduct B) :
    X/crtPrimeBlockProduct A B<crtOddPrimeProduct A := by
  apply (Nat.div_lt_iff_lt_mul (crt_prime_block_modulus_pos A B)).mpr
  have hh := crtInterval_product_identity A B hAB
  change crtOddPrimeProduct A*crtPrimeBlockProduct A B=crtOddPrimeProduct B at hh
  rw [hh]
  exact hX

lemma zero_lower_prime_block (B : ℕ) : crtPrimeBlockModuli 0 B=crtOddPrimeModuli B := by
  unfold crtPrimeBlockModuli
  have he : crtOddPrimeModuli 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := crtOddPrimeModuli_mem.mp hp
    have hp0 : p=0 := by omega
    exact Nat.not_prime_zero (hp0 ▸ hh.2.1)
  rw [he,Finset.sdiff_empty]

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma hab_ranked_primes_monotone (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) : Monotone P := by
  intro a b hab
  by_cases he : a=b
  · rw [he]
  by_cases ha : a=0
  · rw [ha,hzero];omega
  by_contra hn
  have hba : P b≤P a := by omega
  have hcount : oddPrimeCount (P b)≤oddPrimeCount (P a) := by
    change (crtOddPrimeModuli (P b)).card≤(crtOddPrimeModuli (P a)).card
    exact Finset.card_le_card (crtOddPrimeModuli_mono hba)
  rw [hRank a (by omega),hRank b (by omega)] at hcount
  omega

lemma hab_consecutive_block_product_identity (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (offset width n : ℕ) :
    crtOddPrimeProduct (P offset)*(∏ i : Fin n,auxiliaryPrimeBlock P offset width i.val)=
      crtOddPrimeProduct (P (offset+n*width)) := by
  have hmono := hab_ranked_primes_monotone P hzero hPrime hRank
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [←Nat.mul_assoc,ih,ranked_auxiliary_block_is_interval P hzero hPrime hOdd hRank offset width n]
    exact crtInterval_product_identity _ _ (hmono (by nlinarith))

lemma hab_auxiliary_numerator_prefix_bound (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (offset width n X : ℕ)
    (hX : X<crtOddPrimeProduct (P offset)) (B : Fin n → ℕ)
    (hB : ∀ i,B i≤auxiliaryPrimeBlock P offset width i.val) :
    X*(∏ i,B i)<crtOddPrimeProduct (P (offset+n*width)) := by
  rw [←hab_consecutive_block_product_identity P hzero hPrime hOdd hRank offset width n]
  have hpos : 0<∏ i : Fin n,auxiliaryPrimeBlock P offset width i.val := by
    apply Finset.prod_pos
    intro i hi
    unfold auxiliaryPrimeBlock
    apply Finset.prod_pos
    intro k hk
    exact (hPrime _ (by omega)).pos
  have hprod : (∏ i : Fin n,B i)≤∏ i : Fin n,auxiliaryPrimeBlock P offset width i.val :=
    Finset.prod_le_prod' (fun i hi => hB i)
  exact (Nat.mul_le_mul_left X hprod).trans_lt (Nat.mul_lt_mul_of_pos_right hX hpos)


lemma hab_auxiliary_numerator_interval_proof (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (offset width n X : ℕ)
    (hX : X<crtOddPrimeProduct (P offset)) :
    (∏ i : Fin n,auxiliaryPrimeBlock P offset width i.val)=
      crtPrimeBlockProduct (P offset) (P (offset+n*width)) ∧
    X*(∏ i : Fin n,(auxiliaryPrimeBlock P offset width i.val+1)/2)<
      crtOddPrimeProduct (P (offset+n*width)) := by
  have hmono := hab_ranked_primes_monotone P hzero hPrime hRank
  have hApos : 0<crtOddPrimeProduct (P offset) := by
    unfold crtOddPrimeProduct
    exact Finset.prod_pos (fun p hp => (crtOddPrimeModuli_mem.mp hp).2.1.pos)
  have hIdentity := hab_consecutive_block_product_identity P hzero hPrime hOdd hRank offset width n
  have hInterval := crtInterval_product_identity (P offset) (P (offset+n*width)) (hmono (by omega))
  change crtOddPrimeProduct (P offset)*crtPrimeBlockProduct (P offset) (P (offset+n*width))=_ at hInterval
  refine ⟨Nat.eq_of_mul_eq_mul_left hApos (hIdentity.trans hInterval.symm),?_⟩
  apply hab_auxiliary_numerator_prefix_bound P hzero hPrime hOdd hRank offset width n X hX
  intro i
  have hpos : 0<auxiliaryPrimeBlock P offset width i.val := by
    unfold auxiliaryPrimeBlock
    exact Finset.prod_pos (fun k hk => (hPrime _ (by omega)).pos)
  omega

end APSCounting893.Main
end Component_19

open APSCounting893.Main
theorem solution (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (offset width n X : ℕ)
    (hX : X<crtOddPrimeProduct (P offset)) :
    (∏ i : Fin n,auxiliaryPrimeBlock P offset width i.val)=
      crtPrimeBlockProduct (P offset) (P (offset+n*width)) ∧
    X*(∏ i : Fin n,(auxiliaryPrimeBlock P offset width i.val+1)/2)<
      crtOddPrimeProduct (P (offset+n*width)) := by
  exact hab_auxiliary_numerator_interval_proof P hzero hPrime hOdd hRank offset width n X hX
