-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary_from_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:43:54.922246+00:00
-- url     : https://prove2.me/submissions/961bf63d-2e62-46f1-833c-4f103e6dc082

import Definitions.hex_51.hex_ed.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFromReferences
import Theorems.hex_e4.hex_69.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_vocabulary_faithful

open DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFromReferences
open DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFaithful
open DynApproxIdx.Main.NativeGoodPreparedDecoderRebase
open DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.PreparedParseContexts
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeFaithfulExtend
open DynApproxIdx.Main.NativeRunBoundaries (one)

private def TreeUses (q : ℕ) : DynApproxIdx.Main.OrderedNameTable.Node → Prop
  | .leaf e _ => e.2 = q
  | .two _ _ _ a b => TreeUses q a ∨ TreeUses q b
  | .three _ _ _ a b c => TreeUses q a ∨ TreeUses q b ∨ TreeUses q c

private theorem treeUses_mem (q : ℕ) : ∀ t : DynApproxIdx.Main.OrderedNameTable.Node,
    TreeUses q t → ∃ e, e ∈ DynApproxIdx.Main.MeasuredSequence.Tree.contents t ∧ e.2 = q := by
  intro t
  induction t with
  | leaf e measure =>
      intro h
      change e.2 = q at h
      subst q
      exact ⟨e, by simp [DynApproxIdx.Main.MeasuredSequence.Tree.contents], rfl⟩
  | two height count measure a b iha ihb =>
      intro h
      rcases h with ha | hb
      · rcases iha ha with ⟨e, he, hid⟩
        exact ⟨e, by simpa [DynApproxIdx.Main.MeasuredSequence.Tree.contents] using List.mem_append.mpr (Or.inl he), hid⟩
      · rcases ihb hb with ⟨e, he, hid⟩
        exact ⟨e, by simpa [DynApproxIdx.Main.MeasuredSequence.Tree.contents] using List.mem_append.mpr (Or.inr he), hid⟩
  | three height count measure a b c iha ihb ihc =>
      intro h
      rcases h with ha | hb | hc
      · rcases iha ha with ⟨e, he, hid⟩
        exact ⟨e, by simp [DynApproxIdx.Main.MeasuredSequence.Tree.contents, he], hid⟩
      · rcases ihb hb with ⟨e, he, hid⟩
        exact ⟨e, by simp [DynApproxIdx.Main.MeasuredSequence.Tree.contents, he], hid⟩
      · rcases ihc hc with ⟨e, he, hid⟩
        exact ⟨e, by simp [DynApproxIdx.Main.MeasuredSequence.Tree.contents, he], hid⟩

private theorem uses_encode_tree (q : ℕ) : ∀ t : DynApproxIdx.Main.OrderedNameTable.Node,
    DynApproxIdx.Main.NativeGoodPreparedDecoderRebase.Uses q (DynApproxIdx.Main.SignatureArena.encode t) ↔ TreeUses q t := by
  intro t
  induction t with
  | leaf e measure => simp [DynApproxIdx.Main.NativeGoodPreparedDecoderRebase.Uses, TreeUses, DynApproxIdx.Main.SignatureArena.encode]
  | two height count measure a b iha ihb =>
      simp [DynApproxIdx.Main.NativeGoodPreparedDecoderRebase.Uses, TreeUses, DynApproxIdx.Main.SignatureArena.encode, iha, ihb]
  | three height count measure a b c iha ihb ihc =>
      simp [DynApproxIdx.Main.NativeGoodPreparedDecoderRebase.Uses, TreeUses, DynApproxIdx.Main.SignatureArena.encode, iha, ihb, ihc]

private theorem flatBoundsUses (x : DynApproxIdx.Main.OrderedNameTable.Table) (L : List DynApproxIdx.Main.ParseSymbol)
    (hbound : ∀ e ∈ DynApproxIdx.Main.MeasuredSequence.flatten x, e.2 < L.length) :
    ∀ t ∈ x, ∀ q, DynApproxIdx.Main.NativeGoodPreparedDecoderRebase.Uses q
      (DynApproxIdx.Main.SignatureArena.encode t) → q < L.length := by
  intro t ht q hq
  cases x with
  | none => simp at ht
  | some root =>
      have htr : root = t := by simpa using ht
      cases htr
      have htree := (uses_encode_tree q t).mp hq
      obtain ⟨e, he, hid⟩ := treeUses_mem q t htree
      have hflat : e ∈ DynApproxIdx.Main.MeasuredSequence.flatten (some t) := by
        simpa [DynApproxIdx.Main.MeasuredSequence.flatten] using he
      simpa [hid] using hbound e hflat

theorem solution : DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFromReferences.Spec := by
  intro op x decode name L i hfaith hbound hname id hid
  exact DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary_faithful op x decode name L i hfaith
    (flatBoundsUses x L hbound) hname id hid
