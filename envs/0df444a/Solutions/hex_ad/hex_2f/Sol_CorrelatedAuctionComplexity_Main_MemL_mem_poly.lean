-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.mem_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:34:28.371557+00:00
-- url     : https://prove2.me/submissions/8a94b00d-1293-4fa4-bb75-73eb0dac8886

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Theorems.hex_7b.hex_fc.Thm_CorrelatedAuctionComplexity_Main_MemL_UL_poly
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.MPCodec
open Turing.MultiTapeTM
theorem natBits_eq (n : ℕ) : natBits n = n.bits := by
  unfold natBits
  rw [Nat.digits_two_eq_bits, List.map_map]
  conv_rhs => rw [← List.map_id n.bits]
  apply List.map_congr_left
  intro b _
  cases b <;> simp
theorem bitsNat_eq (s : Bits) : bitsNat s = ofBits s := by
  unfold bitsNat ofBits
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.foldr_cons, ih]
    cases b <;> simp [Nat.bit] <;> omega
theorem encodeNat_eq (n : ℕ) :
    encodeNat n = List.replicate n.bits.length true ++ false :: n.bits := by
  simp [encodeNat, natBits_eq]
theorem natBits_poly : ComputableTidilyInPolyTime natBits encNat encBits := by
  have : natBits = Nat.bits := funext natBits_eq
  rw [this]; exact ComputableTidilyInPolyTime.natBits
theorem encodeNat_poly : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have : encodeNat = fun n => List.replicate n.bits.length true ++ false :: n.bits :=
    funext encodeNat_eq
  rw [this]
  have hb := ComputableTidilyInPolyTime.natBits
  have hl : ComputableTidilyInPolyTime (fun n : ℕ => n.bits.length) encNat encUnary :=
    ComputableTidilyInPolyTime.length_bits.comp hb
  have hr : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n.bits.length true)
      encNat encBits :=
    ComputableTidilyInPolyTime.listToBits.comp
      (ComputableTidilyInPolyTime.replicate hl (ComputableTidilyInPolyTime.const true))
  exact ComputableTidilyInPolyTime.bitsAppend hr
    (ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const false) hb)
theorem pack_poly : ComputableTidilyInPolyTime pack (encList encNat) encBits := by
  have : pack = fun ns : List ℕ => ns.flatMap (fun n => encodeNat n) := rfl
  rw [this]
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput (list := fun ns => ns)
    (ComputableTidilyInPolyTime.id') (encodeNat_poly.comp (ComputableTidilyInPolyTime.snd _ _))
theorem pack_poly' : ComputableInPolyTime pack (encList encNat) encBits := .of_tidy pack_poly
def kOf (x : Bits) (i : ℕ) : ℕ := (x.drop i).idxOf false
def bodyOf (x : Bits) (i : ℕ) : Bits := (x.drop (i + kOf x i + 1)).take (kOf x i)
def validAt (x : Bits) (i : ℕ) : Bool :=
  decide (kOf x i < (x.drop i).length) && decide (kOf x i ≤ (x.drop (i + kOf x i + 1)).length) &&
    decide ((ofBits (bodyOf x i)).bits = bodyOf x i)
abbrev St := ℕ × (List ℕ × Bool)
abbrev encSt : St ↪ List Bool := encPair encUnary (encPair (encList encNat) encBool)
def stepU (x : Bits) (st : St) : St :=
  if st.2.2 && decide (st.1 < x.length) then
    (if validAt x st.1 then (st.1 + 2 * kOf x st.1 + 1, (ofBits (bodyOf x st.1) :: st.2.1, true))
      else (st.1, (st.2.1, false)))
  else st
def finU (x : Bits) : St := (stepU x)^[x.length] (0, ([], true))
def finOut (x : Bits) (st : St) : Option (List ℕ) :=
  if st.2.2 && decide (x.length ≤ st.1) then some st.2.1.reverse else none
theorem prefixLength_eq (s : Bits) : prefixLength s =
    if s.idxOf false < s.length then some (s.idxOf false, s.drop (s.idxOf false + 1)) else none := by
  induction s with
  | nil => simp [prefixLength]
  | cons b s ih =>
    cases b
    · simp [prefixLength]
    · simp only [prefixLength, ih, List.idxOf_cons, List.length_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
theorem readNat_drop (x : Bits) (i : ℕ) :
    readNat (x.drop i) = if validAt x i then
      some (ofBits (bodyOf x i), x.drop (i + 2 * kOf x i + 1)) else none := by
  have ht : (x.drop i).drop (kOf x i + 1) = x.drop (i + kOf x i + 1) := by
    rw [List.drop_drop]; (try congr 1); (try omega)
  have hrest : (x.drop (i + kOf x i + 1)).drop (kOf x i) = x.drop (i + 2 * kOf x i + 1) := by
    rw [List.drop_drop]; (try congr 1); (try omega)
  have hk : (x.drop i).idxOf false = kOf x i := rfl
  unfold readNat
  rw [prefixLength_eq, hk, ht]
  by_cases h1 : kOf x i < (x.drop i).length
  · rw [if_pos h1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases h2 : kOf x i ≤ (x.drop (i + kOf x i + 1)).length
    · rw [if_pos h2]
      simp only [bitsNat_eq, natBits_eq, hrest]
      by_cases h3 : (ofBits (bodyOf x i)).bits = bodyOf x i
      · have hv : validAt x i = true := by simp only [validAt, h1, h2, h3, decide_true, Bool.and_self]
        rw [if_pos hv]
        unfold bodyOf at h3
        simp [h3, bodyOf]
      · have hv : validAt x i = false := by simp only [validAt, h3, decide_false, Bool.and_false]
        rw [hv]
        unfold bodyOf at h3
        simp [h3]
    · rw [if_neg h2]
      have hv : validAt x i = false := by simp only [validAt, h2, decide_false, Bool.and_false, Bool.false_and]
      rw [hv]; rfl
  · rw [if_neg h1]
    have hv : validAt x i = false := by simp only [validAt, h1, decide_false, Bool.and_false, Bool.false_and]
    rw [hv]; rfl
theorem stepU_false (x : Bits) (i : ℕ) (acc : List ℕ) :
    stepU x (i, (acc, false)) = (i, (acc, false)) := by simp [stepU]
theorem iter_false (x : Bits) (n i : ℕ) (acc : List ℕ) :
    (stepU x)^[n] (i, (acc, false)) = (i, (acc, false)) :=
  Function.iterate_fixed (stepU_false x i acc) n
theorem iter_spec (x : Bits) (fuel : ℕ) : ∀ (i : ℕ) (acc : List ℕ),
    finOut x ((stepU x)^[fuel] (i, (acc, true))) =
      (unpackAux fuel (x.drop i)).map (fun ns => acc.reverse ++ ns) := by
  induction fuel with
  | zero =>
    intro i acc
    simp only [Function.iterate_zero, id, finOut, unpackAux, List.drop_eq_nil_iff, Bool.true_and]
    by_cases h : x.length ≤ i <;> simp [h]
  | succ fuel ih =>
    intro i acc
    rw [Function.iterate_succ_apply]
    by_cases hi : i < x.length
    · have hne : x.drop i ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      simp only [unpackAux, hne, if_false, readNat_drop]
      by_cases hv : validAt x i
      · have : stepU x (i, (acc, true)) =
            (i + 2 * kOf x i + 1, (ofBits (bodyOf x i) :: acc, true)) := by
          simp [stepU, hi, hv]
        rw [this, ih]
        simp only [hv, if_true]
        simp only [Option.bind_eq_bind, Option.bind_some]
        generalize unpackAux fuel (x.drop (i + 2 * kOf x i + 1)) = o
        cases o <;> simp
      · have : stepU x (i, (acc, true)) = (i, (acc, false)) := by simp [stepU, hi, hv]
        rw [this, iter_false]
        simp [finOut, hv]
    · have : stepU x (i, (acc, true)) = (i, (acc, true)) := by simp [stepU, hi]
      rw [this, Function.iterate_fixed this]
      have hnil : x.drop i = [] := by simp [List.drop_eq_nil_iff]; omega
      simp [finOut, hnil, unpackAux]; omega
theorem unpack_eq_finOut (x : Bits) : unpack x = finOut x (finU x) := by
  have := iter_spec x x.length 0 []
  simp only [List.drop_zero, List.reverse_nil, List.nil_append, Option.map_id'] at this
  rw [unpack, finU, this]
theorem kOf_poly : ComputableTidilyInPolyTime (fun p : Bits × ℕ => kOf p.1 p.2)
    (encPair encBits encUnary) encUnary := by
  unfold kOf
  fun_prop
theorem bodyOf_poly : ComputableTidilyInPolyTime (fun p : Bits × ℕ => bodyOf p.1 p.2)
    (encPair encBits encUnary) encBits := by
  unfold bodyOf
  have := kOf_poly
  fun_prop
theorem validAt_poly : ComputableTidilyInPolyTime (fun p : Bits × ℕ => validAt p.1 p.2)
    (encPair encBits encUnary) encBool := by
  unfold validAt
  have := kOf_poly
  have := bodyOf_poly
  fun_prop
theorem stepU_poly : ComputableTidilyInPolyTime (fun q : Bits × St => stepU q.1 q.2)
    (encPair encBits encSt) encSt := by
  unfold stepU
  have := kOf_poly
  have := bodyOf_poly
  have := validAt_poly
  fun_prop
theorem encSt_length (i : ℕ) (acc : List ℕ) (b : Bool) :
    (encSt (i, (acc, b))).length = 2 * i + 2 * (encList encNat acc).length + 3 := by
  simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
    List.length_singleton]
  omega
theorem stepU_growth (x : Bits) (st : St) :
    (encSt (stepU x st)).length ≤ (encSt st).length + (8 * x.length + 8) := by
  obtain ⟨i, acc, b⟩ := st
  by_cases hc : (b && decide (i < x.length)) = true
  · by_cases hv : validAt x i = true
    · have : stepU x (i, (acc, b)) =
          (i + 2 * kOf x i + 1, (ofBits (bodyOf x i) :: acc, true)) := by
        simp only [stepU, hc, hv, if_true]
      rw [this, encSt_length, encSt_length]
      have hbits : (ofBits (bodyOf x i)).bits = bodyOf x i := by
        simp only [validAt, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hv.2
      have hk : kOf x i ≤ x.length := by
        simp only [validAt, Bool.and_eq_true, decide_eq_true_eq] at hv
        have := hv.1.1
        simp only [List.length_drop] at this
        omega
      have hb : (bodyOf x i).length ≤ kOf x i := by
        unfold bodyOf; exact List.length_take_le _ _
      have hcons : (encList encNat (ofBits (bodyOf x i) :: acc)).length =
          2 * (bodyOf x i).length + 1 + (encList encNat acc).length := by
        rw [length_encList, length_encList]
        simp [encNat_apply, hbits]
      rw [hcons]
      omega
    · have : stepU x (i, (acc, b)) = (i, (acc, false)) := by
        simp only [stepU, hc, if_true]
        simp [hv]
      rw [this, encSt_length, encSt_length]
      omega
  · have : stepU x (i, (acc, b)) = (i, (acc, b)) := by
      simp only [stepU]
      simp [hc]
    rw [this]
    omega
theorem finU_poly : ComputableTidilyInPolyTime finU encBits encSt := by
  unfold finU
  refine ComputableTidilyInPolyTime.iterateWithInput_of_bounded_growth
    (count := fun x : Bits => x.length) (init := fun _ => (0, ([], true))) (step := stepU)
    ComputableTidilyInPolyTime.length_bits (ComputableTidilyInPolyTime.const _) stepU_poly
    (growth := fun x => 8 * x.length + 8) ⟨?_, fun x st => stepU_growth x st⟩
  refine PolyBounded.of_forall_le 16 1 (fun x => ?_)
  simp only [encBits, Function.Embedding.refl_apply, pow_one]
  omega
def unpackL (s : Bits) : List ℕ := (unpack s).getD []
theorem unpackL_eq (s : Bits) :
    unpackL s = if ((finU s).2.2 && decide (s.length ≤ (finU s).1)) then (finU s).2.1.reverse
      else [] := by
  unfold unpackL
  rw [unpack_eq_finOut, finOut]
  split_ifs with h <;> simp_all
theorem unpackL_poly : ComputableTidilyInPolyTime unpackL encBits (encList encNat) := by
  have : unpackL = fun s => if ((finU s).2.2 && decide (s.length ≤ (finU s).1)) then
      (finU s).2.1.reverse else [] := funext unpackL_eq
  rw [this]
  have := finU_poly
  fun_prop
open Encoding (encRat)
theorem intCode_poly : ComputableTidilyInPolyTime intCode encIntBin encNat := by
  unfold intCode
  have h1 := ComputableTidilyInPolyTime.intBin_isNeg
  have h2 := ComputableTidilyInPolyTime.intBin_natAbs
  fun_prop
theorem intDecode_poly : ComputableTidilyInPolyTime intDecode encNat encIntBin := by
  unfold intDecode
  have hid : ComputableTidilyInPolyTime (fun z : ℕ => z) encNat encNat := .id'
  have h2c : ComputableTidilyInPolyTime (fun _ : ℕ => (2 : ℕ)) encNat encNat := .const _
  have h0c : ComputableTidilyInPolyTime (fun _ : ℕ => (0 : ℕ)) encNat encNat := .const _
  have hdiv : ComputableTidilyInPolyTime (fun z : ℕ => z / 2) encNat encNat :=
    ComputableTidilyInPolyTime.binary_div' hid h2c
  have hmod : ComputableTidilyInPolyTime (fun z : ℕ => decide (z % 2 = 0)) encNat encBool :=
    ComputableTidilyInPolyTime.decide_eq' (ComputableTidilyInPolyTime.binary_mod' hid h2c) h0c
  have hc : ComputableTidilyInPolyTime (fun z : ℕ => ((z / 2 : ℕ) : ℤ)) encNat encIntBin :=
    ComputableTidilyInPolyTime.intBin_natCast.comp hdiv
  exact ComputableTidilyInPolyTime.ite_decide hmod hc
    (ComputableTidilyInPolyTime.intBin_neg.comp hc)
theorem ratCode_poly : ComputableTidilyInPolyTime ratCode encRat (encList encNat) := by
  unfold ratCode
  have hn : ComputableTidilyInPolyTime (fun q : ℚ => intCode q.num) encRat encNat :=
    intCode_poly.comp (ComputableInPolyTime.rat_num).tidy
  have hd : ComputableTidilyInPolyTime (fun q : ℚ => q.den) encRat encNat :=
    (ComputableInPolyTime.rat_den).tidy
  fun_prop
theorem encodeRat_poly : ComputableTidilyInPolyTime encodeRat encRat encBits :=
  pack_poly.comp ratCode_poly
theorem ratAt_poly : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair (encList encNat) encUnary) encRat := by
  unfold ratAt
  have ha : ComputableInPolyTime (fun p : List ℕ × ℕ => intDecode (p.1.getD p.2 0))
      (encPair (encList encNat) encUnary) encIntBin := by
    have := intDecode_poly
    exact .of_tidy (by fun_prop)
  have hidx : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.2 + 1)
      (encPair (encList encNat) encUnary) encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp
      ((ComputableTidilyInPolyTime.snd _ _).prod (ComputableTidilyInPolyTime.const 1))
  have hg : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0)
      (encPair (encList encNat) encUnary) encNat :=
    (ComputableTidilyInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((ComputableTidilyInPolyTime.fst _ _).prod hidx)
  have hb : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0 + 1)
      (encPair (encList encNat) encUnary) encNat :=
    .of_tidy (ComputableTidilyInPolyTime.binary_add' hg (ComputableTidilyInPolyTime.const 1))
  exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_intCast' ha)
    (ComputableInPolyTime.rat_natCast' hb)).tidy
end CorrelatedAuctionComplexity.Main.MPCodec
namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev eNs : List ℕ ↪ List Bool := encList encNat
abbrev eCl : List (ℕ × ℚ) ↪ List Bool := encList (encPair encNat encRat)
theorem nsOf_poly : ComputableInPolyTime nsOf encBits eNs := .of_tidy MPCodec.unpackL_poly
@[fun_prop] theorem nsOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f e encBits) :
    ComputableInPolyTime (fun a => nsOf (f a)) e eNs :=
  nsOf_poly.comp (f := nsOf) (g := f) hf
theorem ratAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair eNs encUnary) encRat := .of_tidy MPCodec.ratAt_poly
@[fun_prop] theorem ratAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => ratAt (f a) (i a)) e encRat :=
  ratAt_poly.comp (f := fun p : List ℕ × ℕ => ratAt p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
theorem capL_poly (j : ℕ) : ComputableInPolyTime (fun ns : List ℕ => min (ns.getD j 0) ns.length)
    eNs encUnary := by
  have h : (fun ns : List ℕ => min (ns.getD j 0) ns.length) =
      fun ns : List ℕ => min ns.length (ns.getD j 0) := funext fun _ => min_comm _ _
  rw [h]
  have h1 : ComputableInPolyTime (fun ns : List ℕ => ns.length) eNs encUnary :=
    ComputableInPolyTime.length_list encNat
  have h2 : ComputableInPolyTime (fun ns : List ℕ => ns.getD j 0) eNs encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id')
      (ComputableInPolyTime.const j) 0
  exact ComputableInPolyTime.binary_min_unary' h1 h2
theorem nOf_poly : ComputableInPolyTime nOf eNs encUnary := capL_poly 0
theorem kOf_poly : ComputableInPolyTime kOf eNs encUnary := capL_poly 1
theorem mOf_poly : ComputableInPolyTime mOf eNs encUnary := capL_poly 2
@[fun_prop] theorem nOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => nOf (f a)) e encUnary :=
  nOf_poly.comp (f := nOf) (g := f) hf
@[fun_prop] theorem kOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => kOf (f a)) e encUnary :=
  kOf_poly.comp (f := kOf) (g := f) hf
@[fun_prop] theorem mOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => mOf (f a)) e encUnary :=
  mOf_poly.comp (f := mOf) (g := f) hf
attribute [local irreducible] nOf kOf mOf
theorem bidAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => bidAt p.1 p.2)
    (encPair eNs encUnary) encRat := by
  unfold bidAt
  fun_prop
@[fun_prop] theorem bidAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => bidAt (f a) (i a)) e encRat :=
  bidAt_poly.comp (f := fun p : List ℕ × ℕ => bidAt p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
theorem valAt_poly : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => valAt p.1.1 p.1.2 p.2)
    (encPair (encPair eNs encUnary) encUnary) encRat := by
  unfold valAt
  fun_prop
@[fun_prop] theorem valAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {d i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hd : ComputableInPolyTime d e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => valAt (f a) (d a) (i a)) e encRat :=
  valAt_poly.comp (f := fun p : (List ℕ × ℕ) × ℕ => valAt p.1.1 p.1.2 p.2)
    (g := fun a => ((f a, d a), i a)) ((hf.prod hd).prod hi)
attribute [local irreducible] bidAt valAt
end CorrelatedAuctionComplexity.Main.MemL
namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM
open Encoding (encRat)
theorem typesRaw_poly : ComputableInPolyTime
    (fun p : List ℕ × ℕ => (((List.range (mOf p.1)).map fun d => valAt p.1 d p.2).dedup))
    (encPair eNs encUnary) (encList encRat) := by
  have h : ComputableInPolyTime
      (fun p : List ℕ × ℕ => ((List.range (mOf p.1)).map fun d => valAt p.1 d p.2))
      (encPair eNs encUnary) (encList encRat) := by fun_prop
  exact ComputableInPolyTime.listDedup h
theorem typesL_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => typesL p.1 p.2)
    (encPair eNs encUnary) (encList encRat) := by
  unfold typesL
  have hle : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℚ × ℚ => decide (p.2.1 ≤ p.2.2))
      (encPair (encPair eNs encUnary) (encPair encRat encRat)) encBool := by fun_prop
  exact ComputableInPolyTime.listMergeSort (le := fun _ a b => decide (a ≤ b)) typesRaw_poly hle
    (fun _ a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun _ a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total a b)
@[fun_prop] theorem typesL_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => typesL (f a) (i a)) e (encList encRat) :=
  typesL_poly.comp (f := fun p : List ℕ × ℕ => typesL p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
attribute [local irreducible] typesL
theorem clonesL_poly : ComputableInPolyTime clonesL eNs eCl := by
  unfold clonesL
  have hi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℚ => p.1.2) 
      (encPair (encPair eNs encUnary) encRat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (f := fun n : ℕ => n) (g := fun p : (List ℕ × ℕ) × ℚ => p.1.2)
      (by fun_prop)
  have hpair : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℚ => (p.1.2, p.2))
      (encPair (encPair eNs encUnary) encRat) (encPair encNat encRat) :=
    hi.prod (by fun_prop)
  have hin : ComputableInPolyTime (fun p : List ℕ × ℕ => (typesL p.1 p.2).map fun v => (p.2, v))
      (encPair eNs encUnary) (encList (encPair encNat encRat)) :=
    ComputableInPolyTime.mapWithInput (f := fun p v => (p.2, v)) typesL_poly hpair
  exact ComputableInPolyTime.flatMapWithInput (f := fun ns i => (typesL ns i).map fun v => (i, v))
    (list := fun ns => List.range (nOf ns)) (by fun_prop) hin
@[fun_prop] theorem clonesL_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => clonesL (f a)) e eCl :=
  clonesL_poly.comp (f := clonesL) (g := f) hf
attribute [local irreducible] clonesL
theorem dimL_poly : ComputableInPolyTime dimL eNs encUnary := by
  unfold dimL
  have h : ComputableInPolyTime (fun ns : List ℕ => (clonesL ns).length) eNs encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encRat)).comp clonesL_poly
  fun_prop
theorem dimOf_poly : ComputableInPolyTime dimOf encBits encUnary := by
  unfold dimOf
  exact dimL_poly.comp nsOf_poly
end CorrelatedAuctionComplexity.Main.MemL
namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM
open Encoding (encRat)
theorem castU_poly {α : Type} {e : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f e encUnary) :
    ComputableInPolyTime (fun a => (f a : ℚ)) e encRat :=
  ComputableInPolyTime.rat_natCast'
    (ComputableInPolyTime.unary_to_binary.comp (f := fun n : ℕ => n) (g := f) hf)
theorem natCeil_eq (q : ℚ) : ⌈q⌉₊ = (-⌊-q⌋).toNat := by
  rw [Int.floor_neg, neg_neg, Int.ceil_toNat]
theorem natCeil_poly {α : Type} {e : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f e encRat) :
    ComputableInPolyTime (fun a => ⌈f a⌉₊) e encNat := by
  have h : (fun a => ⌈f a⌉₊) = fun a => (-⌊-f a⌋).toNat := funext fun a => natCeil_eq (f a)
  rw [h]
  have h1 : ComputableInPolyTime (fun a => -⌊-f a⌋) e encIntBin := by fun_prop
  exact ComputableInPolyTime.intBin_toNat.comp (f := Int.toNat) (g := fun a => -⌊-f a⌋) h1
theorem hOf_poly (ε : ℚ) : ComputableInPolyTime (fun K : ℕ => hOf ε K) encUnary encRat := by
  have h : (fun K : ℕ => hOf ε K) = fun K : ℕ =>
      (min ε 1) ^ 2 / (16 * ((K : ℚ) * ((K : ℚ) * (K : ℚ)))) / (8 * ((K : ℚ) + 1)) := by
    funext K; simp only [hOf, deltaOf, pow_three]
  rw [h]
  have hK : ComputableInPolyTime (fun K : ℕ => (K : ℚ)) encUnary encRat :=
    castU_poly (f := fun K : ℕ => K) ComputableInPolyTime.id'
  fun_prop
@[fun_prop] theorem hOf_poly' (ε : ℚ) {α : Type} {e : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f e encUnary) : ComputableInPolyTime (fun a => hOf ε (f a)) e encRat :=
  (hOf_poly ε).comp (f := fun K : ℕ => hOf ε K) (g := f) hf
attribute [local irreducible] hOf
theorem lipOf_poly (ε : ℚ) : ComputableInPolyTime (fun p : ℕ × ℕ => lipOf ε p.1 p.2)
    (encPair encUnary encUnary) encRat := by
  have h : (fun p : ℕ × ℕ => lipOf ε p.1 p.2) = fun p : ℕ × ℕ =>
      8 * ((p.1 : ℚ) + 2) * (((p.2 : ℚ) + 1) * (((p.2 : ℚ) + 1) * ((p.2 : ℚ) + 1))) / hOf ε p.2 := by
    funext p; simp only [lipOf, pow_three]
  rw [h]
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 : ℚ)) (encPair encUnary encUnary) encRat :=
    castU_poly (f := fun p : ℕ × ℕ => p.1) (by fun_prop)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 : ℚ)) (encPair encUnary encUnary) encRat :=
    castU_poly (f := fun p : ℕ × ℕ => p.2) (by fun_prop)
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => hOf ε p.2) (encPair encUnary encUnary) encRat :=
    hOf_poly' ε (by fun_prop)
  fun_prop
@[fun_prop] theorem lipOf_poly' (ε : ℚ) {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun a => lipOf ε (f a) (g a)) e encRat :=
  (lipOf_poly ε).comp (f := fun p : ℕ × ℕ => lipOf ε p.1 p.2) (g := fun a => (f a, g a)) (hf.prod hg)
attribute [local irreducible] lipOf
theorem gridOf_poly (ε : ℚ) : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => gridOf ε p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encUnary) encNat := by
  unfold gridOf
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.2 : ℚ))
      (encPair (encPair encUnary encUnary) encUnary) encRat :=
    castU_poly (f := fun p : (ℕ × ℕ) × ℕ => p.2) (by fun_prop)
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => lipOf ε p.1.1 p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encRat := lipOf_poly' ε (by fun_prop) (by fun_prop)
  have hh : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => hOf ε p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encRat := hOf_poly' ε (by fun_prop)
  have hX : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      ((p.2 : ℚ) + 1) * ((p.2 : ℚ) * (2 * ((p.2 : ℚ) + 1) * (1 + lipOf ε p.1.1 p.1.2) + 2)) /
        hOf ε p.1.2) (encPair (encPair encUnary encUnary) encUnary) encRat := by fun_prop
  have hc := natCeil_poly hX
  exact ComputableInPolyTime.binary_add.comp (f := fun p : ℕ × ℕ => p.1 + p.2)
    (g := fun p : (ℕ × ℕ) × ℕ => (_, 1)) (hc.prod (ComputableInPolyTime.const 1))
theorem MOf_poly (ε : ℚ) : ComputableInPolyTime (MOf ε) encBits encNat := by
  unfold MOf
  have h1 : ComputableInPolyTime (fun s : List Bool => nOf (nsOf s)) encBits encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun s : List Bool => kOf (nsOf s)) encBits encUnary := by fun_prop
  exact (gridOf_poly ε).comp (f := fun p : (ℕ × ℕ) × ℕ => gridOf ε p.1.1 p.1.2 p.2)
    (g := fun s => ((nOf (nsOf s), kOf (nsOf s)), dimOf s)) ((h1.prod h2).prod dimOf_poly)
end CorrelatedAuctionComplexity.Main.MemL
namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev eQL : List ℚ ↪ List Bool := encList encRat
theorem legalSum_poly {α : Type} {e : α ↪ List Bool} {ns : α → List ℕ} {v : α → ℚ}
    {f : α → ℕ → ℚ} (hns : ComputableInPolyTime ns e eNs) (hv : ComputableInPolyTime v e encRat)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair e encUnary) encRat) :
    ComputableInPolyTime (fun a => legalSum (ns a) (v a) (f a)) e encRat := by
  unfold legalSum
  have ht : ComputableInPolyTime (fun p : α × ℕ => decide (bidAt (ns p.1) p.2 ≤ v p.1))
      (encPair e encUnary) encBool := by fun_prop
  have hl : ComputableInPolyTime
      (fun a => (List.range (kOf (ns a))).filter fun i => decide (bidAt (ns a) i ≤ v a))
      e (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (test := fun a i => decide (bidAt (ns a) i ≤ v a))
      (by fun_prop) ht
  have hm := ComputableInPolyTime.mapWithInput (f := f) hl hf
  exact ComputableInPolyTime.rat_sum' hm
attribute [local irreducible] legalSum
abbrev eRho : ((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ ↪ List Bool :=
  encPair (encPair (encPair eNs eCl) encRat) eQL
theorem rhoBody_poly : ComputableInPolyTime
    (fun q : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ =>
      if bidAt q.1.1.1.1 (q.2 % kOf q.1.1.1.1) ≤ (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2 then
        (q.1.2.getD q.2 0 + q.1.1.2) /
          (legalSum q.1.1.1.1 (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2
              (fun a => q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0) +
            q.1.1.2 * legalSum q.1.1.1.1 (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2 (fun _ => 1))
      else 0)
    (encPair eRho encUnary) encRat := by
  have hns : ComputableInPolyTime (fun q : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ => q.1.1.1.1)
      (encPair eRho encUnary) eNs := by fun_prop
  have hc : ComputableInPolyTime (fun q : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ =>
      q.2 / kOf q.1.1.1.1) (encPair eRho encUnary) encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun q : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ =>
      (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2) (encPair eRho encUnary) encRat := by
    have h1 : ComputableInPolyTime (fun q : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ =>
        q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)) (encPair eRho encUnary) (encPair encNat encRat) :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) hc (0, 0)
    fun_prop
  have hs1 := legalSum_poly (f := fun (q : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ) a =>
      q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0) hns hv (by fun_prop)
  have hs2 := legalSum_poly (f := fun (_ : (((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ) × ℕ) (_ : ℕ) =>
      (1 : ℚ)) hns hv (by fun_prop)
  fun_prop
theorem rhoL_poly : ComputableInPolyTime
    (fun p : ((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ => rhoL p.1.1.1 p.1.1.2 p.1.2 p.2) eRho eQL := by
  unfold rhoL
  dsimp only
  have hr : ComputableInPolyTime (fun p : ((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ =>
      List.range (p.1.1.2.length * kOf p.1.1.1)) eRho (encList encUnary) := by
    have h1 : ComputableInPolyTime (fun p : ((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ =>
        p.1.1.2.length) eRho encUnary :=
      (ComputableInPolyTime.length_list (encPair encNat encRat)).comp
        (f := fun l : List (ℕ × ℚ) => l.length) (g := fun p : ((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ =>
          p.1.1.2) (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.mapWithInput hr rhoBody_poly
@[fun_prop] theorem rhoL_poly' {α : Type} {e : α ↪ List Bool} {ns : α → List ℕ}
    {cl : α → List (ℕ × ℚ)} {h : α → ℚ} {z : α → List ℚ}
    (hns : ComputableInPolyTime ns e eNs) (hcl : ComputableInPolyTime cl e eCl)
    (hh : ComputableInPolyTime h e encRat) (hz : ComputableInPolyTime z e eQL) :
    ComputableInPolyTime (fun a => rhoL (ns a) (cl a) (h a) (z a)) e eQL :=
  rhoL_poly.comp (f := fun p : ((List ℕ × List (ℕ × ℚ)) × ℚ) × List ℚ => rhoL p.1.1.1 p.1.1.2 p.1.2 p.2)
    (g := fun a => (((ns a, cl a), h a), z a)) (((hns.prod hcl).prod hh).prod hz)
attribute [local irreducible] rhoL
theorem ansOf_poly (ε : ℚ) : ComputableInPolyTime (fun p : List Bool × List ℚ => ansOf ε p.1 p.2)
    (encPair encBits eQL) encBits := by
  unfold ansOf
  have hr : ComputableInPolyTime (fun p : List Bool × List ℚ =>
      rhoL (nsOf p.1) (clonesL (nsOf p.1)) (hOf ε (kOf (nsOf p.1))) p.2) (encPair encBits eQL) eQL := by
    fun_prop
  have hrc : ComputableInPolyTime (fun p : (List Bool × List ℚ) × ℚ => ratCode p.2)
      (encPair (encPair encBits eQL) encRat) eNs :=
    (ComputableInPolyTime.of_tidy MPCodec.ratCode_poly).comp (f := ratCode)
      (g := fun p : (List Bool × List ℚ) × ℚ => p.2) (by fun_prop)
  have hfm := ComputableInPolyTime.flatMapWithInput (f := fun _ q => ratCode q) hr hrc
  exact (ComputableInPolyTime.of_tidy MPCodec.pack_poly).comp (f := pack) hfm
abbrev eNash : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ ↪ List Bool :=
  encPair (encPair (encPair eNs eCl) eQL) eQL
abbrev TN := (((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ) × ℕ
theorem nashBody_poly : ComputableInPolyTime
    (fun q : TN =>
      if bidAt q.1.1.1.1 (q.2 % kOf q.1.1.1.1) ≤ (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2 then
        (q.1.1.2.getD q.2 0 + max 0 (q.1.2.getD q.2 0 -
            ((List.range (kOf q.1.1.1.1)).map fun a =>
              q.1.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0 *
                q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0).sum)) /
          (1 + legalSum q.1.1.1.1 (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2
              (fun a => max 0 (q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0 -
                ((List.range (kOf q.1.1.1.1)).map fun a =>
                  q.1.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0 *
                    q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0).sum)))
      else 0)
    (encPair eNash encUnary) encRat := by
  have hns : ComputableInPolyTime (fun q : TN => q.1.1.1.1) (encPair eNash encUnary) eNs := by fun_prop
  have hc : ComputableInPolyTime (fun q : TN => q.2 / kOf q.1.1.1.1) (encPair eNash encUnary)
      encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun q : TN => (q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0)).2)
      (encPair eNash encUnary) encRat := by
    have h1 : ComputableInPolyTime (fun q : TN => q.1.1.1.2.getD (q.2 / kOf q.1.1.1.1) (0, 0))
        (encPair eNash encUnary) (encPair encNat encRat) :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) hc (0, 0)
    fun_prop
  have hut : ComputableInPolyTime (fun q : TN =>
      ((List.range (kOf q.1.1.1.1)).map fun a =>
        q.1.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0 *
          q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0).sum) (encPair eNash encUnary) encRat := by
    fun_prop
  have hs := legalSum_poly (f := fun (q : TN) a =>
      max 0 (q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0 -
        ((List.range (kOf q.1.1.1.1)).map fun a =>
          q.1.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0 *
            q.1.2.getD (q.2 / kOf q.1.1.1.1 * kOf q.1.1.1.1 + a) 0).sum)) hns hv (by
    have hut' : ComputableInPolyTime (fun p : TN × ℕ =>
        ((List.range (kOf p.1.1.1.1.1)).map fun a =>
          p.1.1.1.2.getD (p.1.2 / kOf p.1.1.1.1.1 * kOf p.1.1.1.1.1 + a) 0 *
            p.1.1.2.getD (p.1.2 / kOf p.1.1.1.1.1 * kOf p.1.1.1.1.1 + a) 0).sum)
        (encPair (encPair eNash encUnary) encUnary) encRat :=
      hut.comp (f := fun q : TN => _) (g := fun p : TN × ℕ => p.1) (by fun_prop)
    fun_prop)
  fun_prop
theorem nashL_poly : ComputableInPolyTime
    (fun p : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ => nashL p.1.1.1 p.1.1.2 p.1.2 p.2) eNash eQL := by
  unfold nashL
  dsimp only
  have hr : ComputableInPolyTime (fun p : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ =>
      List.range (p.1.1.2.length * kOf p.1.1.1)) eNash (encList encUnary) := by
    have h1 : ComputableInPolyTime (fun p : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ =>
        p.1.1.2.length) eNash encUnary :=
      (ComputableInPolyTime.length_list (encPair encNat encRat)).comp
        (f := fun l : List (ℕ × ℚ) => l.length) (g := fun p : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ =>
          p.1.1.2) (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.mapWithInput hr nashBody_poly
@[fun_prop] theorem nashL_poly' {α : Type} {e : α ↪ List Bool} {ns : α → List ℕ}
    {cl : α → List (ℕ × ℚ)} {σ U : α → List ℚ}
    (hns : ComputableInPolyTime ns e eNs) (hcl : ComputableInPolyTime cl e eCl)
    (hσ : ComputableInPolyTime σ e eQL) (hU : ComputableInPolyTime U e eQL) :
    ComputableInPolyTime (fun a => nashL (ns a) (cl a) (σ a) (U a)) e eQL :=
  nashL_poly.comp (f := fun p : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ => nashL p.1.1.1 p.1.1.2 p.1.2 p.2)
    (g := fun a => (((ns a, cl a), σ a), U a)) (((hns.prod hcl).prod hσ).prod hU)
@[fun_prop] theorem UL_poly' {α : Type} {e : α ↪ List Bool} {ns : α → List ℕ}
    {cl : α → List (ℕ × ℚ)} {σ : α → List ℚ}
    (hns : ComputableInPolyTime ns e eNs) (hcl : ComputableInPolyTime cl e eCl)
    (hσ : ComputableInPolyTime σ e eQL) :
    ComputableInPolyTime (fun a => UL (ns a) (cl a) (σ a)) e eQL :=
  UL_poly.comp (f := fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ => UL p.1.1 p.1.2 p.2)
    (g := fun a => ((ns a, cl a), σ a)) ((hns.prod hcl).prod hσ)
attribute [local irreducible] nashL UL
theorem cubeMap_poly (ε : ℚ) : ComputableInPolyTime (fun p : List Bool × List ℚ => cubeMap ε p.1 p.2)
    (encPair encBits eQL) eQL := by
  unfold cubeMap
  dsimp only
  have hns : ComputableInPolyTime (fun p : List Bool × List ℚ => nsOf p.1) (encPair encBits eQL) eNs := by
    fun_prop
  have hcl : ComputableInPolyTime (fun p : List Bool × List ℚ => clonesL (nsOf p.1))
      (encPair encBits eQL) eCl := by fun_prop
  have hr : ComputableInPolyTime (fun p : List Bool × List ℚ =>
      rhoL (nsOf p.1) (clonesL (nsOf p.1)) (hOf ε (kOf (nsOf p.1))) p.2) (encPair encBits eQL) eQL := by
    fun_prop
  have hU := UL_poly' hns hcl hr
  exact nashL_poly' hns hcl hr hU
theorem mem_poly_MP (ε : ℚ) :
    ComputableInPolyTime dimOf encBits encUnary ∧
    ComputableInPolyTime (MOf ε) encBits encNat ∧
    ComputableInPolyTime (fun p : List Bool × List ℚ => cubeMap ε p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat) ∧
    ComputableInPolyTime (fun p : List Bool × List ℚ => ansOf ε p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) encBits :=
  ⟨dimOf_poly, MOf_poly ε, cubeMap_poly ε, ansOf_poly ε⟩
end CorrelatedAuctionComplexity.Main.MemL
open CorrelatedAuctionComplexity.Main.MemL Turing.MultiTapeTM in
theorem solution (ε : ℚ) :
    ComputableInPolyTime dimOf encBits encUnary ∧
    ComputableInPolyTime (MOf ε) encBits encNat ∧
    ComputableInPolyTime (fun p : List Bool × List ℚ => cubeMap ε p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat) ∧
    ComputableInPolyTime (fun p : List Bool × List ℚ => ansOf ε p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) encBits :=
  CorrelatedAuctionComplexity.Main.MemL.mem_poly_MP ε
