-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_modeled_decoder_rebase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:02:38.165541+00:00
-- url     : https://prove2.me/submissions/871f7c95-5646-4b34-a272-a3ac120bb37c

import Definitions.hex_ec.hex_f4.Def_DynApproxIdx_Main_NativeGoodPreparedModeledDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

open DynApproxIdx.Main
open NativeGoodPreparedModeledDecoderRebase NativeGoodPreparedDecoderRebase
open NativeParseLevelsNoLetter NativeFaithfulExtend
open NativeNumericFormation NativeParseLevels NativeEditFringes DualPatchFringes
open OrderedNameTable SignatureArena MeasuredSequence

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
    NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) ↔ TreeUses q t := by
  intro t
  induction t with
  | leaf e measure => simp [NativeGoodPreparedDecoderRebase.Uses, TreeUses, SignatureArena.encode]
  | two height count measure a b iha ihb =>
      simp [NativeGoodPreparedDecoderRebase.Uses, TreeUses, SignatureArena.encode, iha, ihb]
  | three height count measure a b c iha ihb ihc =>
      simp [NativeGoodPreparedDecoderRebase.Uses, TreeUses, SignatureArena.encode, iha, ihb, ihc]

private theorem model_covers_decoder (x : OrderedNameTable.Table) (L : List ParseSymbol)
    (hm : NumericParsePass.models x L) :
    ∀ t, t ∈ x → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) →
      NativeFaithfulExtend.vocDec L q ∈ L := by
  intro t ht q hq
  have hTree : TreeUses q t := (uses_encode_tree q t).mp hq
  obtain ⟨e, he, hid⟩ := treeUses_mem q t hTree
  have hflat : e ∈ MeasuredSequence.flatten x := by
    cases hx : x with
    | none => simp [hx] at ht
    | some node =>
        have : t = node := by simpa [hx] using ht.symm
        subst t
        simpa [MeasuredSequence.flatten, hx] using he
  rcases hm.2.2.2 e hflat with ⟨s, hget, _⟩
  have hget' : L[q]? = some s := by simpa [hid] using hget
  have hs : s ∈ L := (List.mem_iff_getElem?).2 ⟨q, hget'⟩
  simpa [NativeFaithfulExtend.vocDec, hget'] using hs

theorem solution :
    NativeGoodPreparedModeledDecoderRebase.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L L' id char hImage hmodels hdec hname hprefix hnamed
  have hcovered : ∀ t, t ∈ xs 0 → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → decs 0 q ∈ L := by
    intro t ht q hq
    have hmem := model_covers_decoder (xs 0) L hmodels t ht q hq
    simpa [hdec, NativeFaithfulExtend.vocDec] using hmem
  have hcanonical : ∀ x, x ∈ L → names 0 x = L.idxOf x := by
    intro x hx
    simpa [hname, NativeFaithfulExtend.vocName] using rfl
  exact native_good_prepared_decoder_rebase ops arenas D H top U rows xs dones decs names state
    L L' id char hImage hprefix hcanonical hcovered hnamed

