-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.budget_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:53:34.826406+00:00
-- url     : https://prove2.me/submissions/50d59150-8366-440b-bc91-66686da09d44

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Parse

namespace HypergraphUnreliability.FPRAS.Parse.D1T

theorem natCode_pt : ComputableTidilyInPolyTime (fun x : ℕ => natCode x) encNat encBits := by
  unfold natCode
  fun_prop

@[fun_prop]
theorem natCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encNat) :
    ComputableTidilyInPolyTime (fun a => natCode (f a)) encIn encBits := natCode_pt.comp hf

@[fun_prop]
theorem natCode_un' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => natCode (f a)) encIn encBits :=
  natCode_pt.comp (unary_to_binary.comp hf)

example : ComputableTidilyInPolyTime (fun e : List ℕ × (ℕ × ℕ) => natCode e.2.1)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by
  fun_prop

example : ComputableTidilyInPolyTime (fun e : List ℕ × (ℕ × ℕ) => natCode e.1.length)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by
  fun_prop

theorem flatMap_natCode_pt {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableTidilyInPolyTime l encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun a => (l a).flatMap natCode) encIn encBits :=
  flatMapToBitsWithInput (f := fun _ v => natCode v) hl (natCode_pt.comp (snd _ _))

theorem edgeCode_pt : ComputableTidilyInPolyTime (fun e : List ℕ × (ℕ × ℕ) => edgeCode e)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by
  unfold edgeCode
  have h1 := flatMap_natCode_pt (fst (encList encNat) (encPair encNat encNat))
  have h0 : ComputableTidilyInPolyTime (fun e : List ℕ × (ℕ × ℕ) => natCode e.1.length)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by fun_prop
  have h2 : ComputableTidilyInPolyTime (fun e : List ℕ × (ℕ × ℕ) => natCode e.2.1)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by fun_prop
  have h3 : ComputableTidilyInPolyTime (fun e : List ℕ × (ℕ × ℕ) => natCode e.2.2)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by fun_prop
  exact bitsAppend (bitsAppend (bitsAppend h0 h1) h2) h3


def ltStep (s : Bool × ℕ) (b : Bool) : Bool × ℕ := if s.1 && b then (true, s.2 + 1) else (false, s.2)

lemma foldl_ltStep_false (u : List Bool) (c : ℕ) : u.foldl ltStep (false, c) = (false, c) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ltStep, ih]

lemma foldl_ltStep (u : List Bool) (c : ℕ) : u.foldl ltStep (true, c) = ((u.all id), c + leadTrue u) := by
  induction u generalizing c with
  | nil => simp [leadTrue]
  | cons b u ih =>
    cases b
    · simp [ltStep, foldl_ltStep_false, leadTrue]
    · simp only [List.foldl_cons, ltStep, Bool.and_self, if_true, ih, leadTrue, List.takeWhile_cons,
        id_eq, List.length_cons, List.all_cons, Bool.true_and]
      simp; omega

lemma leadTrue_eq (u : List Bool) : leadTrue u = (u.foldl ltStep (true, 0)).2 := by
  rw [foldl_ltStep]; simp

theorem leadTrue_pt : ComputableTidilyInPolyTime leadTrue encBits encUnary := by
  have hstep : ComputableTidilyInPolyTime (fun p : (Bool × ℕ) × Bool => ltStep p.1 p.2)
      (encPair (encPair encBool encUnary) encBool) (encPair encBool encUnary) := by
    unfold ltStep; fun_prop
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (list := fun u : List Bool => u)
    (init := fun _ => ((true, 0) : Bool × ℕ)) id' (const _) hstep (growth := 1) (by
      intro s b
      unfold ltStep
      split_ifs <;> simp [encUnary_apply])
  have h2 := (snd encBool encUnary).comp h
  simpa [Function.comp_def, ← leadTrue_eq] using h2


@[fun_prop]
theorem leadTrue_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => leadTrue (f a)) encIn encUnary := leadTrue_pt.comp hf

@[fun_prop]
theorem bitsDrop' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).drop (c a)) encIn encBits :=
  (dropUnary (encA := encBool) (encL := encBits)).comp (hf.prod hc)

@[fun_prop]
theorem bitsTake' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).take (c a)) encIn encBits :=
  listToBits.comp (listTakeWithInput (bitsToList.comp hf) hc)

@[fun_prop]
theorem ofBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ofBits (f a)) encIn encNat := bitsToNat.comp hf

theorem readTok_pt : ComputableTidilyInPolyTime readTok (encPair encBits (encList encNat))
    (encPair encBits (encList encNat)) := by
  unfold readTok
  fun_prop


lemma bits_ofBits_length_le (w : List Bool) : (ofBits w).bits.length ≤ w.length := by
  rw [bits_ofBits]
  exact (List.rdropWhile_prefix (p := fun b => !b) (l := w)).length_le

lemma readTok_growth (s : List Bool × List ℕ) :
    (encPair encBits (encList encNat) (readTok s)).length ≤
      (encPair encBits (encList encNat) s).length + 2 := by
  unfold readTok
  split_ifs with h
  · omega
  · simp only [length_encPair, encBits_apply, length_encList, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encNat_apply, List.length_drop]
    have h1 := bits_ofBits_length_le ((s.1.drop (leadTrue s.1 + 1)).take (leadTrue s.1))
    simp only [List.length_take, List.length_drop] at h1
    have h2 : min (leadTrue s.1) (s.1.length - (leadTrue s.1 + 1)) ≤ s.1.length - (leadTrue s.1 + 1) :=
      Nat.min_le_right _ _
    have h3 : min (leadTrue s.1) (s.1.length - (leadTrue s.1 + 1)) ≤ leadTrue s.1 := Nat.min_le_left _ _
    omega

theorem tokens_pt : ComputableTidilyInPolyTime tokens encBits (encList encNat) := by
  unfold tokens
  have hinit : ComputableTidilyInPolyTime (fun w : List Bool => ((w, []) : List Bool × List ℕ))
      encBits (encPair encBits (encList encNat)) := by fun_prop
  have h := iterate_of_bounded_growth (count := fun w : List Bool => w.length) length_bits hinit
    readTok_pt (growth := 2) readTok_growth
  exact (snd encBits (encList encNat)).comp h


@[fun_prop]
theorem minUB' {γ : Type} {encIn : γ ↪ List Bool} {c v : γ → ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encUnary) (hv : ComputableTidilyInPolyTime v encIn encNat) :
    ComputableTidilyInPolyTime (fun a => min (c a) (v a)) encIn encUnary :=
  (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.of_tidy hc)
    (ComputableInPolyTime.of_tidy hv)).tidy

abbrev encEdge : (List ℕ × (ℕ × ℕ)) ↪ List Bool := encPair (encList encNat) (encPair encNat encNat)
abbrev encES : (List ℕ × List (List ℕ × (ℕ × ℕ))) ↪ List Bool := encPair (encList encNat) (encList encEdge)

theorem readEdge_pt : ComputableTidilyInPolyTime readEdge encES encES := by
  unfold readEdge
  fun_prop


lemma encList_sublist_le {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

lemma elem_le_encList {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    2 * (enc a).length + 1 ≤ (encList enc l).length := by
  have := encList_sublist_le enc (List.singleton_sublist.mpr h)
  simpa [encList_cons, length_frame] using this

lemma length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [encList_cons]; omega

lemma headD_bits_le {u : List ℕ} (j : ℕ) :
    ((u.drop j).headD 0).bits.length ≤ (encList encNat u).length := by
  cases h : u.drop j with
  | nil => simp
  | cons a r =>
    have ha : a ∈ u := List.mem_of_mem_drop (show a ∈ u.drop j by rw [h]; simp)
    have := elem_le_encList encNat ha
    simp only [encNat_apply] at this
    simp; omega

lemma readEdge_new_le (u : List ℕ) (k : ℕ) :
    (encEdge ((u.drop 1).take k, ((u.drop (k + 1)).headD 0, (u.drop (k + 2)).headD 0))).length ≤
      5 * (encList encNat u).length + 2 := by
  have h1 : (encList encNat ((u.drop 1).take k)).length ≤ (encList encNat u).length :=
    encList_sublist_le _ ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have h2 := headD_bits_le (u := u) (k + 1)
  have h3 := headD_bits_le (u := u) (k + 2)
  simp only [encEdge, length_encPair, encNat_apply]
  omega

theorem edgesOf_pt : ComputableTidilyInPolyTime edgesOf (encList encNat) encES := by
  unfold edgesOf
  have hcount : ComputableTidilyInPolyTime (fun t : List ℕ => min t.length (t.headD 0))
      (encList encNat) encUnary := by fun_prop
  have hinit : ComputableTidilyInPolyTime
      (fun t : List ℕ => ((t.drop 1, []) : List ℕ × List (List ℕ × (ℕ × ℕ))))
      (encList encNat) encES := by fun_prop
  refine (iterate_spec hcount hinit readEdge_pt
    (fun t i st => List.IsSuffix st.1 t ∧ st.2.length ≤ i ∧
      ∀ e ∈ st.2, (encEdge e).length ≤ 5 * (encList encNat t).length + 2)
    (fun t => ⟨List.drop_suffix _ _, by simp, by simp⟩) ?_
    (size := fun t => 2 * (encList encNat t).length + 1 +
      (encList encNat t).length * (10 * (encList encNat t).length + 5))
    (PolyBounded.of_forall_le 20 2 (fun t => by
      have := Nat.zero_le (encList encNat t).length
      nlinarith)) ?_).1
  · intro t i st _ ⟨hsuf, hlen, hall⟩
    refine ⟨(List.drop_suffix _ _).trans hsuf, ?_, ?_⟩
    · simp [readEdge]; omega
    · intro e he
      simp only [readEdge, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hall e he
      · refine (readEdge_new_le st.1 _).trans ?_
        have := encList_sublist_le encNat hsuf.sublist
        omega
  · intro t i st hi ⟨hsuf, hlen, hall⟩
    have hE := encList_sublist_le encNat hsuf.sublist
    have hsum : (encList encEdge st.2).length ≤ st.2.length * (10 * (encList encNat t).length + 5) := by
      rw [length_encList]
      have : ∀ x ∈ st.2.map (fun a => 2 * (encEdge a).length + 1), x ≤ 10 * (encList encNat t).length + 5 := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := hall e he; omega
      simpa using List.sum_le_card_nsmul _ _ this
    have hi' : st.2.length ≤ (encList encNat t).length := by
      have := length_le_encList encNat t
      have : min t.length (t.headD 0) ≤ t.length := Nat.min_le_left _ _
      omega
    have := Nat.mul_le_mul_right (10 * (encList encNat t).length + 5) hi'
    simp only [encES, length_encPair]
    omega

@[fun_prop]
theorem edgesOf_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableTidilyInPolyTime f encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun a => edgesOf (f a)) encIn encES := edgesOf_pt.comp hf

@[fun_prop]
theorem tokens_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => tokens (f a)) encIn (encList encNat) := tokens_pt.comp hf

theorem afterVertices_pt : ComputableTidilyInPolyTime afterVertices (encList encNat) (encList encNat) := by
  unfold afterVertices; fun_prop

@[fun_prop]
theorem afterVertices_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableTidilyInPolyTime f encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun a => afterVertices (f a)) encIn (encList encNat) :=
  afterVertices_pt.comp hf

theorem parseTokens_pt : ComputableTidilyInPolyTime parseTokens (encList encNat) encRawData := by
  unfold parseTokens encRawData
  fun_prop

theorem parseData_pt : ComputableTidilyInPolyTime parseData encBits encRawData := by
  unfold parseData
  exact parseTokens_pt.comp tokens_pt

theorem flatMap_natCode_un {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableTidilyInPolyTime l encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => (l a).flatMap natCode) encIn encBits :=
  flatMapToBitsWithInput (f := fun _ v => natCode v) hl ((natCode_pt.comp unary_to_binary).comp (snd _ _))

theorem rd_n {γ : Type} {encIn : γ ↪ List Bool} {f : γ → RawData}
    (hf : ComputableTidilyInPolyTime f encIn encRawData) :
    ComputableTidilyInPolyTime (fun a => (f a).1) encIn encNat := by
  unfold encRawData at hf; exact (fst _ _).comp hf
theorem rd_edges {γ : Type} {encIn : γ ↪ List Bool} {f : γ → RawData}
    (hf : ComputableTidilyInPolyTime f encIn encRawData) :
    ComputableTidilyInPolyTime (fun a => (f a).2.1) encIn (encList encEdge) := by
  unfold encRawData at hf; exact (fst _ _).comp ((snd _ _).comp hf)
theorem rd_eps {γ : Type} {encIn : γ ↪ List Bool} {f : γ → RawData}
    (hf : ComputableTidilyInPolyTime f encIn encRawData) :
    ComputableTidilyInPolyTime (fun a => (f a).2.2.1) encIn (encPair encNat encNat) := by
  unfold encRawData at hf; exact (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hf))
theorem rd_delta {γ : Type} {encIn : γ ↪ List Bool} {f : γ → RawData}
    (hf : ComputableTidilyInPolyTime f encIn encRawData) :
    ComputableTidilyInPolyTime (fun a => (f a).2.2.2) encIn (encPair encNat encNat) := by
  unfold encRawData at hf; exact (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf))

section
variable {γ : Type} {encIn : γ ↪ List Bool} {f : γ → RawData}
  (hf : ComputableTidilyInPolyTime f encIn encRawData)
include hf
theorem rd_eps1 : ComputableTidilyInPolyTime (fun a => (f a).2.2.1.1) encIn encNat :=
  (fst _ _).comp (rd_eps hf)
theorem rd_eps2 : ComputableTidilyInPolyTime (fun a => (f a).2.2.1.2) encIn encNat :=
  (snd _ _).comp (rd_eps hf)
theorem rd_del1 : ComputableTidilyInPolyTime (fun a => (f a).2.2.2.1) encIn encNat :=
  (fst _ _).comp (rd_delta hf)
theorem rd_del2 : ComputableTidilyInPolyTime (fun a => (f a).2.2.2.2) encIn encNat :=
  (snd _ _).comp (rd_delta hf)
end

theorem encodeCapped_pt : ComputableTidilyInPolyTime (fun p : ℕ × RawData => encodeCapped p.1 p.2)
    (encPair encUnary encRawData) encBits := by
  have hd : ComputableTidilyInPolyTime (fun p : ℕ × RawData => p.2) (encPair encUnary encRawData)
    encRawData := snd _ _
  have hc : ComputableTidilyInPolyTime (fun p : ℕ × RawData => p.1) (encPair encUnary encRawData)
    encUnary := fst _ _
  have hn := rd_n hd
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × RawData => List.range (min p.1 p.2.1))
      (encPair encUnary encRawData) (encList encUnary) := range.comp (minUB' hc hn)
  have h1 := flatMap_natCode_un hr
  have he := rd_edges hd
  have h2 := flatMapToBitsWithInput (f := fun _ e => edgeCode e) he (edgeCode_pt.comp (snd _ _))
  have h0 := natCode_pt' hn
  have h3 := natCode_un' ((length_list encEdge).comp he)
  have h4 := bitsAppend (natCode_pt' (rd_eps1 hd)) (natCode_pt' (rd_eps2 hd))
  have h5 := bitsAppend (natCode_pt' (rd_del1 hd)) (natCode_pt' (rd_del2 hd))
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend h0 h1) (bitsAppend h3 h2)) h4) h5

theorem wfData_pt : ComputableTidilyInPolyTime wfData encRawData encBool := by
  unfold wfData
  have hd : ComputableTidilyInPolyTime (fun d : RawData => d) encRawData encRawData := id'
  have he := rd_edges hd
  have hn := rd_n hd
  have hinner : ComputableTidilyInPolyTime
      (fun p : RawData × (List ℕ × (ℕ × ℕ)) => p.2.1.all (fun v => decide (v < p.1.1)))
      (encPair encRawData encEdge) encBool := by
    have hn' := rd_n (fst encRawData encEdge)
    have hl : ComputableTidilyInPolyTime (fun p : RawData × (List ℕ × (ℕ × ℕ)) => p.2.1)
      (encPair encRawData encEdge) (encList encNat) := (fst _ _).comp (snd _ _)
    exact allWithInput (test := fun p v => decide (v < p.1.1)) hl
      (binary_lt' (snd _ _) (rd_n ((fst _ _).comp (fst (encPair encRawData encEdge) encNat))))
  exact allWithInput (test := fun d e => e.1.all (fun v => decide (v < d.1))) he hinner

theorem isEncoding_pt : ComputableTidilyInPolyTime isEncoding encBits encBool := by
  unfold isEncoding
  have hd := parseData_pt
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => encodeCapped w.length (parseData w))
      encBits encBits :=
    ComputableTidilyInPolyTime.comp (f := fun p : ℕ × RawData => encodeCapped p.1 p.2)
      (g := fun w : List Bool => (w.length, parseData w)) encodeCapped_pt (length_bits.prod hd)
  have hw : ComputableTidilyInPolyTime (fun w : List Bool => wfData (parseData w)) encBits encBool :=
    wfData_pt.comp hd
  have hn : ComputableTidilyInPolyTime (fun w : List Bool => decide ((parseData w).1 ≤ w.length))
      encBits encBool := binary_le' (rd_n hd) (unary_to_binary.comp length_bits)
  have he : ComputableTidilyInPolyTime (fun w : List Bool => decide (encodeCapped w.length (parseData w) = w))
      encBits encBool := decide_eq' hc id'
  exact bool_and' (bool_and' hn hw) he

def tbβ (d : RawData) : ℕ := (d.2.1.map (fun e => Nat.size e.2.2 + 2)).sum
def tbL (d : RawData) : ℕ := d.1 * tbβ d + d.1
def tbm (d : RawData) : ℕ := d.2.1.length
def tbc (d : RawData) : ℕ := (d.2.2.1.2 + d.2.2.1.1 - 1) / d.2.2.1.1
def tbQ (d : RawData) : ℕ := Nat.size (64 * tbL d * tbm d * tbc d)
def tbsd (d : RawData) : ℕ := Nat.size d.2.2.2.2

lemma totalBitsData_eq (d : RawData) : totalBitsData d =
    (2 * tbsd d + 1) * (512 * (d.1 * (d.1 - 1) / 2) * tbc d ^ 2 + 1) *
      (d.1 * d.1 * (tbL d * (2 * tbm d) * tbQ d)) := rfl

theorem totalBitsData_pt : ComputableTidilyInPolyTime totalBitsData encRawData encNat := by
  have hd : ComputableTidilyInPolyTime (fun d : RawData => d) encRawData encRawData := id'
  have hn := rd_n hd
  have he := rd_edges hd
  have hm : ComputableTidilyInPolyTime tbm encRawData encNat :=
    unary_to_binary.comp ((length_list encEdge).comp he)
  have hβl : ComputableTidilyInPolyTime (fun d : RawData => d.2.1.map (fun e => Nat.size e.2.2 + 2))
      encRawData (encList encNat) := by
    refine mapWithInput (f := fun _ e => Nat.size e.2.2 + 2) he ?_
    have h1 : ComputableTidilyInPolyTime (fun p : RawData × (List ℕ × (ℕ × ℕ)) => p.2.2.2)
        (encPair encRawData encEdge) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
    have h2 : ComputableTidilyInPolyTime (fun p : RawData × (List ℕ × (ℕ × ℕ)) => Nat.size p.2.2.2)
        (encPair encRawData encEdge) encNat :=
      unary_to_binary.comp (ComputableInPolyTime.binary_size.tidy.comp h1)
    exact binary_add' h2 (const 2)
  have hβ : ComputableTidilyInPolyTime tbβ encRawData encNat := binary_sum.comp hβl
  have he1 := rd_eps1 hd
  have he2 := rd_eps2 hd
  have hd2 := rd_del2 hd
  have hsd : ComputableTidilyInPolyTime tbsd encRawData encNat :=
    unary_to_binary.comp (ComputableInPolyTime.binary_size.tidy.comp hd2)
  have hL : ComputableTidilyInPolyTime tbL encRawData encNat := binary_add' (binary_mul' hn hβ) hn
  have hc : ComputableTidilyInPolyTime tbc encRawData encNat :=
    binary_div' (binary_sub' (binary_add' he2 he1) (const 1)) he1
  have hQ : ComputableTidilyInPolyTime tbQ encRawData encNat := by
    have : ComputableTidilyInPolyTime (fun d => 64 * tbL d * tbm d * tbc d) encRawData encNat :=
      binary_mul' (binary_mul' (binary_mul' (const 64) hL) hm) hc
    exact unary_to_binary.comp (ComputableInPolyTime.binary_size.tidy.comp this)
  have hch : ComputableTidilyInPolyTime (fun d : RawData => d.1 * (d.1 - 1) / 2) encRawData encNat :=
    binary_div' (binary_mul' hn (binary_sub' hn (const 1))) (const 2)
  have hr : ComputableTidilyInPolyTime (fun d => 2 * tbsd d + 1) encRawData encNat :=
    binary_add' (binary_mul' (const 2) hsd) (const 1)
  have hS : ComputableTidilyInPolyTime (fun d : RawData => 512 * (d.1 * (d.1 - 1) / 2) * tbc d ^ 2 + 1)
      encRawData encNat :=
    binary_add' (binary_mul' (binary_mul' (const 512) hch) (binary_pow' hc (const 2))) (const 1)
  have hsb : ComputableTidilyInPolyTime (fun d : RawData => d.1 * d.1 * (tbL d * (2 * tbm d) * tbQ d))
      encRawData encNat :=
    binary_mul' (binary_mul' hn hn) (binary_mul' (binary_mul' hL (binary_mul' (const 2) hm)) hQ)
  have := binary_mul' (binary_mul' hr hS) hsb
  exact this

end HypergraphUnreliability.FPRAS.Parse.D1T
namespace HypergraphUnreliability.FPRAS.Parse.D1C

lemma ofBits_bits' (a : ℕ) : Turing.MultiTapeTM.ofBits a.bits = a := Nat.foldr_bit_bits a

lemma natCode_eq (a : ℕ) : natCode a = List.replicate a.bits.length true ++ false :: a.bits := by
  simp [natCode]

lemma leadTrue_natCode (a : ℕ) (rest : List Bool) : leadTrue (natCode a ++ rest) = a.bits.length := by
  rw [natCode_eq]
  unfold leadTrue
  generalize a.bits.length = k
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma readTok_natCode (a : ℕ) (rest : List Bool) (acc : List ℕ) :
    readTok (natCode a ++ rest, acc) = (rest, acc ++ [a]) := by
  unfold readTok
  rw [if_neg (by simp [natCode])]
  simp only [leadTrue_natCode]
  rw [natCode_eq]
  have h1 : (List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (2 * a.bits.length + 1) = rest := by
    apply List.drop_left'
    simp; omega
  have h2 : ((List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (a.bits.length + 1)).take a.bits.length = a.bits := by
    rw [show List.replicate a.bits.length true ++ false :: a.bits ++ rest =
      (List.replicate a.bits.length true ++ [false]) ++ (a.bits ++ rest) by simp]
    rw [List.drop_left' (by simp)]
    simp
  rw [h1, h2, ofBits_bits']

lemma readTok_nil (acc : List ℕ) : readTok ([], acc) = ([], acc) := by simp [readTok]

lemma iterate_readTok (l : List ℕ) (rest : List Bool) (acc : List ℕ) :
    readTok^[l.length] (l.flatMap natCode ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readTok_natCode, ih]
    simp

lemma natCode_length_pos (a : ℕ) : 1 ≤ (natCode a).length := by simp [natCode]; omega

lemma length_le_flatMap (l : List ℕ) : l.length ≤ (l.flatMap natCode).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := natCode_length_pos a; omega

theorem tokens_flatMap (l : List ℕ) : tokens (l.flatMap natCode) = l := by
  unfold tokens
  have hle := length_le_flatMap l
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, Nat.add_comm, Function.iterate_add_apply]
  have := iterate_readTok l [] []
  simp only [List.append_nil, List.nil_append] at this
  rw [this]
  have hfix : ∀ j : ℕ, readTok^[j] (([] : List Bool), l) = ([], l) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, readTok_nil, ih]
  rw [hfix]

def edgeTok (e : List ℕ × (ℕ × ℕ)) : List ℕ := e.1.length :: e.1 ++ [e.2.1, e.2.2]

def dataTokens (c : ℕ) (d : RawData) : List ℕ :=
  d.1 :: List.range (min c d.1) ++ (d.2.1.length :: d.2.1.flatMap edgeTok) ++
    [d.2.2.1.1, d.2.2.1.2, d.2.2.2.1, d.2.2.2.2]

lemma edgeCode_eq (e : List ℕ × (ℕ × ℕ)) : edgeCode e = (edgeTok e).flatMap natCode := by
  simp [edgeCode, edgeTok]

lemma encodeCapped_eq (c : ℕ) (d : RawData) :
    encodeCapped c d = (dataTokens c d).flatMap natCode := by
  have hfe : ∀ l : List (List ℕ × (ℕ × ℕ)), l.flatMap edgeCode = (l.flatMap edgeTok).flatMap natCode := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [List.flatMap_cons, List.flatMap_append, ih, edgeCode_eq]
  simp [encodeCapped, dataTokens, hfe]

lemma readEdge_edgeTok (e : List ℕ × (ℕ × ℕ)) (rest : List ℕ) (acc : List (List ℕ × (ℕ × ℕ))) :
    readEdge (edgeTok e ++ rest, acc) = (rest, acc ++ [e]) := by
  obtain ⟨vs, a, b⟩ := e
  have hk : min (edgeTok (vs, a, b) ++ rest).length ((edgeTok (vs, a, b) ++ rest).headD 0) = vs.length := by
    simp [edgeTok]; omega
  unfold readEdge
  simp only [hk]
  simp [edgeTok, List.drop_append]

lemma iterate_readEdge (l : List (List ℕ × (ℕ × ℕ))) (rest : List ℕ) (acc : List (List ℕ × (ℕ × ℕ))) :
    readEdge^[l.length] (l.flatMap edgeTok ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readEdge_edgeTok, ih]
    simp

lemma length_le_flatMap_edgeTok (l : List (List ℕ × (ℕ × ℕ))) : l.length ≤ (l.flatMap edgeTok).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, edgeTok]; omega

theorem parseTokens_dataTokens (c : ℕ) (d : RawData) (hc : d.1 ≤ c) :
    parseTokens (dataTokens c d) = d := by
  obtain ⟨n, edges, ⟨e1, e2⟩, ⟨d1, d2⟩⟩ := d
  simp only at hc
  have hmin : min c n = n := Nat.min_eq_right hc
  have hav : afterVertices (dataTokens c (n, edges, (e1, e2), (d1, d2))) =
      edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2] := by
    unfold afterVertices dataTokens
    simp only [List.cons_append, List.headD_cons, List.length_cons, List.length_append, List.length_range, hmin]
    rw [Nat.min_eq_right (by omega)]
    simp [List.drop_append]
  have hed : edgesOf (edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2]) =
      ([e1, e2, d1, d2], edges) := by
    unfold edgesOf
    have hl := length_le_flatMap_edgeTok edges
    have : min (edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2]).length
        ((edges.length :: edges.flatMap edgeTok ++ [e1, e2, d1, d2]).headD 0) = edges.length := by
      simp only [List.cons_append, List.length_cons, List.length_append, List.headD_cons]; omega
    rw [this]
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
    rw [iterate_readEdge]
    simp
  unfold parseTokens
  rw [hav, hed]
  simp [dataTokens]

theorem parseData_encodeCapped (c : ℕ) (d : RawData) (hc : d.1 ≤ c) :
    parseData (encodeCapped c d) = d := by
  unfold parseData
  rw [encodeCapped_eq, tokens_flatMap, parseTokens_dataTokens c d hc]

theorem encode_eq_encodeCapped (x : RawInstance) (c : ℕ) (hc : x.n ≤ c) :
    x.encode = encodeCapped c (toData x) := by
  have hmin : min c x.n = x.n := Nat.min_eq_right hc
  simp only [RawInstance.encode, encodeCapped, toData, listCode, List.length_range, hmin,
    List.length_map, fracCode, List.flatMap_map, List.append_assoc]
  congr 3
  · congr 1
    apply List.flatMap_congr
    intro e _
    simp [edgeCode, listCode, fracCode, List.flatMap_map]

lemma n_le_encode_length (x : RawInstance) : x.n ≤ x.encode.length := by
  have h1 : (List.range x.n).length ≤ ((List.range x.n).flatMap natCode).length := length_le_flatMap _
  simp only [List.length_range] at h1
  simp only [RawInstance.encode, listCode, List.length_append]
  omega

theorem parseData_encode (x : RawInstance) : parseData x.encode = toData x := by
  rw [encode_eq_encodeCapped x x.encode.length (n_le_encode_length x)]
  exact parseData_encodeCapped _ _ (by simpa [toData] using n_le_encode_length x)

theorem toData_injective (x y : RawInstance) (h : toData x = toData y) : x = y := by
  obtain ⟨n, ex, εx, δx⟩ := x
  obtain ⟨n', ey, εy, δy⟩ := y
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, he, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  have hε : εx = εy := by cases εx; cases εy; simp_all
  have hδ : δx = δy := by cases δx; cases δy; simp_all
  have hinj : Function.Injective (fun e : RawEdge n => (e.verts.map Fin.val, (e.fail.num, e.fail.den))) := by
    intro a b hab
    obtain ⟨va, ⟨na, da⟩⟩ := a
    obtain ⟨vb, ⟨nb, db⟩⟩ := b
    simp only [Prod.mk.injEq] at hab
    obtain ⟨hv, rfl, rfl⟩ := hab
    have : va = vb := List.map_injective_iff.mpr Fin.val_injective hv
    subst this; rfl
  have : ex = ey := (List.map_injective_iff.mpr hinj) he
  subst this; subst hε; subst hδ; rfl

theorem encode_injective' (x y : RawInstance) (h : x.encode = y.encode) : x = y := by
  apply toData_injective
  rw [← parseData_encode, ← parseData_encode, h]

def ofData (d : RawData) : RawInstance :=
  ⟨d.1, d.2.1.map (fun e => ⟨e.1.filterMap (fun v => if h : v < d.1 then some ⟨v, h⟩ else none),
    ⟨e.2.1, e.2.2⟩⟩), ⟨d.2.2.1.1, d.2.2.1.2⟩, ⟨d.2.2.2.1, d.2.2.2.2⟩⟩

lemma map_val_filterMap (n : ℕ) (l : List ℕ) (h : ∀ v ∈ l, v < n) :
    (l.filterMap (fun v => if h : v < n then some (⟨v, h⟩ : Fin n) else none)).map Fin.val = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a < n := h a (by simp)
    rw [List.filterMap_cons, dif_pos ha]
    simp only [List.map_cons]
    rw [ih (fun v hv => h v (by simp [hv]))]

lemma toData_ofData (d : RawData) (hwf : wfData d = true) : toData (ofData d) = d := by
  obtain ⟨n, edges, ⟨e1, e2⟩, ⟨d1, d2⟩⟩ := d
  simp only [wfData, List.all_eq_true, decide_eq_true_eq] at hwf
  simp only [toData, ofData, List.map_map]
  congr 1
  simp only [Prod.mk.injEq, and_true]
  conv_rhs => rw [← List.map_id edges]
  apply List.map_congr_left
  intro e he
  obtain ⟨vs, a, b⟩ := e
  simp only [Function.comp_apply, id_eq, Prod.mk.injEq, and_true]
  exact map_val_filterMap n vs (hwf _ he)

lemma wfData_toData (x : RawInstance) : wfData (toData x) = true := by
  simp [wfData, toData]

theorem isEncoding_iff (w : List Bool) : isEncoding w = true ↔ ∃ x : RawInstance, x.encode = w := by
  constructor
  · intro h
    simp only [isEncoding, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hwf⟩, he⟩ := h
    refine ⟨ofData (parseData w), ?_⟩
    rw [encode_eq_encodeCapped _ w.length (by simpa [ofData] using hn), toData_ofData _ hwf, he]
  · rintro ⟨x, rfl⟩
    have hn := n_le_encode_length x
    simp only [isEncoding, Bool.and_eq_true, decide_eq_true_eq, parseData_encode, wfData_toData,
      and_true]
    exact ⟨by simpa [toData] using hn, (encode_eq_encodeCapped x _ hn).symm⟩

end HypergraphUnreliability.FPRAS.Parse.D1C

namespace HypergraphUnreliability.FPRAS.Parse.D1C

theorem totalBitsData_toData (x : RawInstance) : totalBitsData (toData x) = Discrete.totalBits x := by
  have hβ : ((toData x).2.1.map (fun e => Nat.size e.2.2 + 2)).sum = Discrete.β x := by
    simp only [toData, List.map_map, Discrete.β, Discrete.denOf]
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  have hch : x.n * (x.n - 1) / 2 = x.n.choose 2 := (Nat.choose_two_right x.n).symm
  simp only [totalBitsData, hβ]
  simp only [toData, List.length_map, hch]
  rfl


def budgetW (w : List Bool) : ℕ := if isEncoding w then totalBitsData (parseData w) else 0

theorem bridgeBudget_eq (w : List Bool) : Discrete.bridgeBudget w = budgetW w := by
  unfold Discrete.bridgeBudget budgetW
  by_cases h : ∃ x : RawInstance, x.encode = w
  · rw [dif_pos h, if_pos ((isEncoding_iff w).mpr h)]
    have hs := Classical.choose_spec h
    generalize Classical.choose h = y at hs
    subst hs
    rw [parseData_encode, totalBitsData_toData]
  · rw [dif_neg h, if_neg (fun h' => h ((isEncoding_iff w).mp (by simpa using h')))]

theorem bridgeCountCode_eq (b : ℕ) : bridgeCountCode b = frame (b.bits.reverse) := rfl

end HypergraphUnreliability.FPRAS.Parse.D1C

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Parse
  HypergraphUnreliability.FPRAS.Parse.D1T HypergraphUnreliability.FPRAS.Parse.D1C in
theorem solution :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => bridgeCountCode (Discrete.bridgeBudget w) ++ w)
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) := by
  have hB : ComputableTidilyInPolyTime budgetW encBits encNat := by
    unfold budgetW
    exact cond isEncoding_pt (totalBitsData_pt.comp parseData_pt) (const 0)
  have hF : ComputableTidilyInPolyTime (fun w => frame ((budgetW w).bits.reverse)) encBits encBits :=
    (bitsFrame encBits).comp (bitsReverse.comp (natBits.comp hB))
  have h := bitsAppend hF id'
  have heq : (fun w => bridgeCountCode (Discrete.bridgeBudget w) ++ w) =
      (fun w => frame ((budgetW w).bits.reverse) ++ w) := by
    funext w; rw [bridgeBudget_eq, bridgeCountCode_eq]
  rw [heq]
  exact ComputableInPolyTime.of_tidy h
