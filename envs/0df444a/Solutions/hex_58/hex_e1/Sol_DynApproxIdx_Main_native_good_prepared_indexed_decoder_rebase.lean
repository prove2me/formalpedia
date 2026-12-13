-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_indexed_decoder_rebase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:09:41.061406+00:00
-- url     : https://prove2.me/submissions/38c20e3a-1e29-4f64-85a0-3f38a9ec4aa5

import Definitions.hex_29.hex_44.Def_DynApproxIdx_Main_NativeGoodPreparedIndexedDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

open DynApproxIdx.Main
open NativeGoodPreparedIndexedDecoderRebase NativeGoodPreparedDecoderRebase
open NativeParseLevelsNoLetter NativeFaithfulExtend
open NativeNumericFormation NativeParseLevels NativeEditFringes DualPatchFringes
open OrderedNameTable SignatureArena MeasuredSequence PreparedParseContexts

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

private theorem model_bounds_refs (x : OrderedNameTable.Table) (L : List ParseSymbol)
    (hm : NumericParsePass.models x L) :
    ∀ t, t ∈ x → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → q < L.length := by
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
  exact (List.getElem?_eq_some_iff.mp (by simpa [hid] using hget)).1

private theorem image_faithful (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U j : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (h : ImageWithNoLetter ops arenas D H top U rows xs dones decs names state)
    (hj : j < H) (t : OrderedNameTable.Node) (ht : t ∈ xs j) :
    PreparedParseContexts.faithful (ops j) (decs j) (names j) (SignatureArena.encode t) := by
  rcases h.1.1.levels j hj with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfaith⟩
  exact hfaith t ht

private theorem faithful_name_at (op : FragmentPass) (decode : ℕ → ParseSymbol)
    (name : ParseSymbol → ℕ) : ∀ b : Bin,
      PreparedParseContexts.faithful op decode name b →
      ∀ q, NativeGoodPreparedDecoderRebase.Uses q b → name (decode q) = q := by
  intro b
  induction b with
  | tip k n =>
      intro h q hq
      change n = q at hq
      subst q
      change name (decode n) = n ∧ _ ∧ _ at h
      exact h.1
  | fork ar a b iha ihb =>
      intro h q hq
      rcases h with ⟨ha, hb⟩
      rcases hq with hq | hq
      · exact iha ha q hq
      · exact ihb hb q hq

theorem solution :
    NativeGoodPreparedIndexedDecoderRebase.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L L' id char hImage hH hmodels hnodup hname hprefix hnamed
  have hcanonical : ∀ x, x ∈ L → names 0 x = L.idxOf x := by
    intro x hx
    simpa [NativeFaithfulExtend.vocName] using congrFun hname x
  have hcovered : ∀ t, t ∈ xs 0 → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → decs 0 q ∈ L := by
    intro t ht q hq
    have hbound := model_bounds_refs (xs 0) L hmodels t ht q hq
    have hfaith := image_faithful ops arenas D H top U 0 rows xs dones decs names state
      hImage (by omega) t ht
    have hidName := faithful_name_at (ops 0) (decs 0) (names 0)
      (SignatureArena.encode t) hfaith q hq
    have hidx : L.idxOf (decs 0 q) = q := by
      calc
        L.idxOf (decs 0 q) = NativeFaithfulExtend.vocName L (decs 0 q) := rfl
        _ = names 0 (decs 0 q) := (congrFun hname (decs 0 q)).symm
        _ = q := hidName
    have hidxBound : L.idxOf (decs 0 q) < L.length := by rw [hidx]; exact hbound
    have hmem : decs 0 q ∈ L := (List.idxOf_lt_length_iff).mp hidxBound
    exact hmem
  exact native_good_prepared_decoder_rebase ops arenas D H top U rows xs dones decs names state
    L L' id char hImage hprefix hcanonical hcovered hnamed

