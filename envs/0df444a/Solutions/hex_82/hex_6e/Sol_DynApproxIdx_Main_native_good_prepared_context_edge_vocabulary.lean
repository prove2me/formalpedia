-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T12:49:58.851256+00:00
-- url     : https://prove2.me/submissions/dacb1ff1-2ea9-4470-8cfb-0724827fafcb

import Definitions.hex_c4.hex_69.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabulary

namespace DynApproxIdx.Main
open NativeEditFringes DualPatchFringes OrderedNameTable SignatureArena NativeGoodPreparedDecoderRebase
open NativeFaithfulExtend NumericParsePass NativeRunBoundaries MeasuredParseEndpoints PreparedParseContexts
open NativeGoodPreparedContextEdgeVocabulary

private theorem desc_mem (op : FragmentPass) (rev : Bool) (xs : Tokens) :
    ∀ a b, MeasuredParseEndpoints.descriptor op rev (MeasuredParseEndpoints.info op xs) = some (a,b) → a ∈ xs := by
  cases op with
  | runs =>
    cases rev with
    | false =>
      intro a b h
      cases hx : xs.head? with
      | none => simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx] at h
      | some y =>
        have hy : y ∈ xs := by rcases List.head?_eq_some_iff.mp hx with ⟨ys, hys⟩; simp [hys]
        simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx] at h
        rcases h with ⟨rfl, _⟩
        exact hy
    | true =>
      intro a b h
      cases hx : xs.getLast? with
      | none => simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx] at h
      | some y =>
        have hy : y ∈ xs := by rcases List.getLast?_eq_some_iff.mp hx with ⟨ys, hys⟩; simp [hys]
        simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx] at h
        rcases h with ⟨rfl, _⟩
        exact hy
  | half A =>
    cases rev with
    | false =>
      intro a b h
      cases hx : xs.head? with
      | none => simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx] at h
      | some y =>
        have hy : y ∈ xs := by rcases List.head?_eq_some_iff.mp hx with ⟨ys, hys⟩; simp [hys]
        by_cases hA : y ∈ A
        · simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx, hA] at h
        · simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx, hA] at h
          rcases h with ⟨rfl, _⟩
          exact hy
    | true =>
      intro a b h
      cases hx : xs.getLast? with
      | none => simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx] at h
      | some y =>
        have hy : y ∈ xs := by rcases List.getLast?_eq_some_iff.mp hx with ⟨ys, hys⟩; simp [hys]
        by_cases hA : y ∈ A
        · simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx, hA] at h
          rcases h with ⟨rfl, _⟩
          exact hy
        · simp [MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info, hx, hA] at h

private theorem left_tok (op : FragmentPass) (name : ParseSymbol → ℕ) (xs : Tokens) (id : ℕ)
    (h : id ∈ one (NativeEditFringes.left op name xs)) : ∃ x ∈ xs, name x = id := by
  unfold NativeEditFringes.left NativeEditFringes.wire NativeRunBoundaries.one at h
  cases hd : MeasuredParseEndpoints.descriptor op true (MeasuredParseEndpoints.info op xs) with
  | none => simp [hd] at h
  | some pair =>
    cases pair with
    | mk x n =>
      simp [hd] at h
      have hx : x ∈ xs := desc_mem op true xs x n hd
      exact ⟨x, hx, by simpa using h.symm⟩

private theorem right_tok (op : FragmentPass) (name : ParseSymbol → ℕ) (xs : Tokens) (id : ℕ)
    (h : id ∈ one (NativeEditFringes.right op name xs)) : ∃ x ∈ xs, name x = id := by
  unfold NativeEditFringes.right NativeEditFringes.wire NativeRunBoundaries.one at h
  cases hd : MeasuredParseEndpoints.descriptor op false (MeasuredParseEndpoints.info op xs) with
  | none => simp [hd] at h
  | some pair =>
    cases pair with
    | mk x n =>
      simp [hd] at h
      have hx : x ∈ xs := desc_mem op false xs x n hd
      exact ⟨x, hx, by simpa using h.symm⟩

private def TreeUses (q : ℕ) : OrderedNameTable.Node → Prop
  | .leaf e _ => e.2 = q
  | .two _ _ _ a b => TreeUses q a ∨ TreeUses q b
  | .three _ _ _ a b c => TreeUses q a ∨ TreeUses q b ∨ TreeUses q c

private theorem treeUses_mem (q : ℕ) : ∀ t : OrderedNameTable.Node,
    TreeUses q t → ∃ e, e ∈ MeasuredSequence.Tree.contents t ∧ e.2 = q := by
  intro t
  induction t with
  | leaf e measure =>
      intro h
      change e.2 = q at h
      subst q
      exact ⟨e, by simp [MeasuredSequence.Tree.contents], rfl⟩
  | two height count measure a b iha ihb =>
      intro h
      rcases h with ha | hb
      · rcases iha ha with ⟨e, he, hid⟩
        exact ⟨e, by simpa [MeasuredSequence.Tree.contents] using List.mem_append.mpr (Or.inl he), hid⟩
      · rcases ihb hb with ⟨e, he, hid⟩
        exact ⟨e, by simpa [MeasuredSequence.Tree.contents] using List.mem_append.mpr (Or.inr he), hid⟩
  | three height count measure a b c iha ihb ihc =>
      intro h
      rcases h with ha | hb | hc
      · rcases iha ha with ⟨e, he, hid⟩
        exact ⟨e, by simp [MeasuredSequence.Tree.contents, he], hid⟩
      · rcases ihb hb with ⟨e, he, hid⟩
        exact ⟨e, by simp [MeasuredSequence.Tree.contents, he], hid⟩
      · rcases ihc hc with ⟨e, he, hid⟩
        exact ⟨e, by simp [MeasuredSequence.Tree.contents, he], hid⟩

private theorem uses_encode_tree (q : ℕ) : ∀ t : OrderedNameTable.Node,
    Uses q (SignatureArena.encode t) ↔ TreeUses q t := by
  intro t
  induction t with
  | leaf e measure => simp [Uses, TreeUses, SignatureArena.encode]
  | two height count measure a b iha ihb =>
      simp [Uses, TreeUses, SignatureArena.encode, iha, ihb]
  | three height count measure a b c iha ihb ihc =>
      simp [Uses, TreeUses, SignatureArena.encode, iha, ihb, ihc]

private theorem vocDec_mem {L L' : List ParseSymbol} (hp : L <+: L') (q : ℕ)
    (hq : q < L.length) : NativeFaithfulExtend.vocDec L' q ∈ L' := by
  have hq' : q < L'.length := Nat.lt_of_lt_of_le hq hp.length_le
  cases hidx : L'[q]? with
  | none =>
      have hlen : L'.length ≤ q := List.getElem?_eq_none_iff.mp hidx
      omega
  | some x =>
      obtain ⟨hbound, heq⟩ := List.getElem?_eq_some_iff.mp hidx
      have hx : L'[q] ∈ L' := List.getElem_mem hbound
      have hx' : x ∈ L' := by simpa [heq] using hx
      simpa [NativeFaithfulExtend.vocDec, hidx] using hx'

private theorem context_ids_mem (x : OrderedNameTable.Table) (L L' : List ParseSymbol)
    (hp : L <+: L') (hm : NumericParsePass.models x L) :
    ∀ t, t ∈ x → ∀ q, Uses q (SignatureArena.encode t) →
      NativeFaithfulExtend.vocDec L' q ∈ L' := by
  intro t ht q hq
  have hTree : TreeUses q t := (uses_encode_tree q t).mp hq
  obtain ⟨e, he, hid⟩ := treeUses_mem q t hTree
  have hflat : e ∈ MeasuredSequence.flatten x := by
    cases hx : x with
    | none => simp [hx] at ht
    | some node =>
        have htnode : t = node := by simpa [hx] using ht.symm
        subst t
        simpa [MeasuredSequence.flatten, hx] using he
  rcases hm.2.2.2 e hflat with ⟨symbol, hget, _⟩
  have hbound : q < L.length := by
    have := (List.getElem?_eq_some_iff.mp (by simpa [hid] using hget)).1
    exact this
  exact vocDec_mem hp q hbound

private theorem word_vocab (decode : ℕ → ParseSymbol) (L : List ParseSymbol) :
    ∀ b : Bin, (∀ q, Uses q b → decode q ∈ L) →
      ∀ x, x ∈ NativeContextRead.word decode b → x ∈ L := by
  intro b
  induction b with
  | tip k id =>
      intro hu x hx
      simp [NativeContextRead.word] at hx
      subst x
      exact hu id rfl
  | fork ar a b iha ihb =>
      intro hu x hx
      have ha : ∀ q, Uses q a → decode q ∈ L := by intro q hq; exact hu q (Or.inl hq)
      have hb : ∀ q, Uses q b → decode q ∈ L := by intro q hq; exact hu q (Or.inr hq)
      simp only [NativeContextRead.word, List.mem_append] at hx
      rcases hx with hx | hx
      · exact iha ha x hx
      · exact ihb hb x hx

private theorem tokens_vocab (op : FragmentPass) (x : OrderedNameTable.Table)
    (decode : ℕ → ParseSymbol) (L L' : List ParseSymbol)
    (hp : L <+: L') (hdecode : decode = NativeFaithfulExtend.vocDec L')
    (hm : NumericParsePass.models x L) :
    ∀ z, z ∈ NativeEditFringes.sequence decode (DualPatchFringes.form x) → z ∈ L' := by
  cases x with
  | none => simp [NativeEditFringes.sequence, DualPatchFringes.form]
  | some t =>
    have ht : t ∈ (some t : OrderedNameTable.Table) := by simp
    intro z hz
    have hu : ∀ q, Uses q (SignatureArena.encode t) → decode q ∈ L' := by
      intro q hq
      rw [hdecode]
      exact context_ids_mem (some t) L L' hp hm t ht q hq
    simpa [NativeEditFringes.sequence, DualPatchFringes.form] using
      word_vocab decode L' (SignatureArena.encode t) hu z hz

theorem native_good_prepared_context_edge_vocabulary_proof :
    NativeGoodPreparedContextEdgeVocabulary.Spec := by
  intro op x decode name L L' i hm hp hdecode hname id hid
  let tokens := NativeEditFringes.sequence decode (DualPatchFringes.form x)
  have htokens : ∀ z, z ∈ tokens → z ∈ L' := by
    intro z hz
    simpa [tokens] using tokens_vocab op x decode L L' hp hdecode hm z hz
  rcases List.mem_append.mp hid with hl | hr
  · obtain ⟨z, hz, hidz⟩ := left_tok op name (tokens.take i) id hl
    have hz' : z ∈ tokens := List.mem_of_mem_take hz
    have hmem : z ∈ L' := htokens z hz'
    have hidx : L'.idxOf z = id := by
      simpa [hname, NativeFaithfulExtend.vocName] using hidz
    have hget := List.getElem?_idxOf hmem
    rw [hidx] at hget
    exact ⟨z, hget⟩
  · obtain ⟨z, hz, hidz⟩ := right_tok op name (tokens.drop i) id hr
    have hz' : z ∈ tokens := List.mem_of_mem_drop hz
    have hmem : z ∈ L' := htokens z hz'
    have hidx : L'.idxOf z = id := by
      simpa [hname, NativeFaithfulExtend.vocName] using hidz
    have hget := List.getElem?_idxOf hmem
    rw [hidx] at hget
    exact ⟨z, hget⟩

end DynApproxIdx.Main

theorem solution :
    DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabulary.Spec :=
  DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary_proof
